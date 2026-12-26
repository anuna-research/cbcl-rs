//! The whole replay, including nested CBCL calls, runs inside one Wasm store.
#![deny(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use cbcl_core::{
    canonical::{canonical_encode, dialect_hash},
    dialect::Dialect,
    intend::cast_of,
    message::{CausedBy, Message, WrapperType},
    multikey::{Multikey, PublicKeyCodec},
    protocol::{repeat_base_name, BEGIN_KEYWORD},
    sexpr::{Atom, SExpr},
    state::Act,
    store::ThreadId,
    witness::{self, Verifier},
};
use cbcl_parser::{
    parse_and_install_dialect, parse_message,
    state_exports::{admit_with_verifier, Admission},
};
use cbcl_witness_wasm::{
    abi::Request,
    inspection::{CheckContext, DescribeContext, Description},
    Scope, Verdict,
};
use ed25519_dalek::{Signature, VerifyingKey};
use std::collections::{BTreeMap, BTreeSet};

mod policy;
pub use policy::{check, describe};

#[cfg(target_arch = "wasm32")]
mod exports;
fn report(_code: u32) {
    #[cfg(target_arch = "wasm32")]
    exports::cbcl_reason.store(_code, std::sync::atomic::Ordering::Relaxed);
}
cbcl_witness_wasm::inspection_adapter!(describe, check);

#[derive(Clone, Copy, Debug)]
enum Failure {
    Policy = 1,
    Envelope,
    Binding,
    Rejected,
    Query,
    Unavailable,
}
use Failure::*;

impl Failure {
    fn verdict(self) -> Verdict {
        if matches!(self, Unavailable) {
            Verdict::Unknown
        } else {
            Verdict::Invalid
        }
    }
}

struct Context<'a> {
    language: &'a str,
    policy: &'a [SExpr],
    signer: &'a str,
    statement: &'a str,
    scope: Scope,
    simple: &'a Message,
    evidence: &'a SExpr,
}

pub fn verify((pin, request): (String, Request)) -> Verdict {
    let ctx = Context {
        language: &request.name,
        policy: &request.policy,
        signer: &request.signer,
        statement: &request.statement,
        scope: request.scope,
        simple: &request.simple,
        evidence: &request.evidence,
    };
    match (Replay {
        pin: &pin,
        path: vec![],
        parent_nodes: None,
    })
    .prove(&ctx)
    {
        Ok(()) => Verdict::Valid,
        Err(reason) => {
            report(reason as u32);
            reason.verdict()
        }
    }
}

const MAX_ENVELOPES: usize = 32;

struct Replay<'a> {
    pin: &'a str,
    path: Vec<&'a str>,
    parent_nodes: Option<usize>,
}

impl Verifier for Replay<'_> {
    fn verify(&self, request: &witness::Request<'_>) -> Verdict {
        // This offline store contains precisely this language package.
        if request.obligation.pin != self.pin {
            return Verdict::Unknown;
        }
        let ctx = Context {
            language: request.obligation.language,
            policy: request.obligation.policy,
            signer: request.signer,
            statement: request.statement,
            scope: request.scope,
            simple: request.simple,
            evidence: request.evidence,
        };
        self.prove(&ctx)
            .map_or_else(Failure::verdict, |_| Verdict::Valid)
    }
}

fn public_key(actor: &str) -> Option<VerifyingKey> {
    let key = Multikey::parse(actor.strip_prefix('@')?).ok()?;
    if key.codec() != PublicKeyCodec::Ed25519 {
        return None;
    }
    VerifyingKey::from_bytes(key.public_key_bytes().try_into().ok()?).ok()
}

fn authenticate(d: &Dialect, row: &SExpr, root: bool) -> Option<Act> {
    let SExpr::List(pair) = row else { return None };
    let [body, SExpr::Atom(Atom::Str(encoded))] = pair.as_slice() else {
        return None;
    };
    let msg = parse_message(body).ok()?;
    let signed = if root {
        let Message::Wrapped {
            wrapper: WrapperType::WithRoles,
            content,
            ..
        } = &msg
        else {
            return None;
        };
        content.as_ref()
    } else {
        &msg
    };
    let Message::Wrapped {
        wrapper: WrapperType::Signed,
        content,
        ..
    } = signed
    else {
        return None;
    };
    match content.as_ref() {
        Message::Simple { .. } => {}
        Message::Dialect { inner, .. } if matches!(inner.as_ref(), Message::Simple { .. }) => {}
        _ => return None,
    }
    let actor = witness::signer(d, &msg)?.to_owned();
    let signature = Signature::from_slice(&URL_SAFE_NO_PAD.decode(encoded).ok()?).ok()?;
    public_key(&actor)?
        .verify_strict(&canonical_encode(&SExpr::from(&msg)), &signature)
        .ok()?;
    Act::from_message(msg, &actor).ok()
}

impl Replay<'_> {
    // Each child gets a fresh path. Siblings may reuse the same source.
    fn enter<'b>(&'b self, root: &'b str, nodes: usize) -> Result<Replay<'b>, Failure> {
        // Inline evidence is a proper subtree of the enclosing transcript.
        // Keep that invariant explicit even if evidence extraction changes.
        if self.path.contains(&root) || self.parent_nodes.is_some_and(|parent| nodes >= parent) {
            return Err(Rejected);
        }
        let mut path = self.path.clone();
        path.push(root);
        Ok(Replay {
            pin: self.pin,
            path,
            parent_nodes: Some(nodes),
        })
    }

    fn prove(&self, ctx: &Context<'_>) -> Result<(), Failure> {
        let rule = policy::parse(ctx.language, ctx.policy, ctx.scope == Scope::Cast)
            .map_err(|_| Policy)?;
        let (root, opener) = rule.root.resolve(ctx.simple).ok_or(Policy)?;
        let nested = self.enter(root, ctx.evidence.size())?;
        let SExpr::List(items) = ctx.evidence else {
            return Err(Envelope);
        };
        if items.is_empty() {
            return Err(Unavailable);
        }
        let [head, definition, first, rest @ ..] = items.as_slice() else {
            return Err(Envelope);
        };
        if !head.is_symbol("transcript") || rest.len() >= MAX_ENVELOPES {
            return Err(Envelope);
        }
        let registry = parse_and_install_dialect(definition).map_err(|_| Binding)?;
        let d = registry.iter().last().ok_or(Binding)?;
        if d.roles.is_empty() || dialect_hash(d) != rule.dialect {
            return Err(Binding);
        }
        let protocol = d.causal_protocol.as_ref().ok_or(Binding)?;
        let step = |verb: &str| {
            protocol
                .steps
                .keys()
                .any(|name| repeat_base_name(name) == verb)
        };
        let initial = authenticate(d, first, true).ok_or(Envelope)?;
        // A nomination is not an occurrence of a protocol verb. Keep it
        // separate from every source act that can contribute to state.
        if initial.address != root
            || step(&initial.verb)
            || opener.is_some_and(|who| who != initial.signer)
            || !matches!(initial.simple().caused_by(), Some(CausedBy::Begin))
            || cast_of(&initial.message, d)
                .map_err(|_| Binding)?
                .dialect_pin
                .as_deref()
                != Some(rule.dialect)
        {
            return Err(Binding);
        }
        let thread = ThreadId(initial.simple().thread().ok_or(Binding)?.into());
        let mut waiting = BTreeMap::new();
        for row in rest {
            let a = authenticate(d, row, false).ok_or(Envelope)?;
            // The generic causal pipeline also accepts unconstrained
            // messages. A witnessed act must be a role-checked step.
            if !step(&a.verb)
                || a.verb == BEGIN_KEYWORD
                || d.find_performative(&a.verb)
                    .and_then(|p| p.role.as_ref())
                    .is_none()
                || a.simple().thread() != Some(&thread.0)
                || a.predecessors.is_empty()
                || a.address == root
                || waiting.insert(a.address.clone(), a).is_some()
            {
                return Err(Binding);
            }
        }
        // Admit only after every cited predecessor. One deterministic
        // topological order makes execution independent of delivery order.
        let mut known = BTreeSet::new();
        let mut accepted = Vec::new();
        let mut current = initial;
        loop {
            match admit_with_verifier(d, &thread, &accepted, &current, &nested) {
                Admission::Accepted => {}
                Admission::Pending => return Err(Unavailable),
                Admission::Rejected(_) => return Err(Failure::Rejected),
            }
            known.insert(current.address.clone());
            accepted.push(current);
            if waiting.is_empty() {
                break;
            }
            let next = waiting
                .values()
                .find(|a| a.predecessors.iter().all(|p| known.contains(p)));
            let Some(next) = next else {
                let missing = waiting
                    .values()
                    .flat_map(|a| a.predecessors.iter())
                    .any(|p| !known.contains(p) && !waiting.contains_key(p));
                return Err(if missing {
                    Unavailable
                } else {
                    Failure::Rejected
                });
            };
            current = waiting.remove(&next.address.clone()).ok_or(Envelope)?;
        }
        if !rule.query.holds(ctx, d, &accepted) {
            return Err(Query);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn walk(parent: &Replay<'_>, path: &[&str]) -> bool {
        match path.split_first() {
            Some((r, rest)) => parent
                .enter(r, path.len())
                .is_ok_and(|child| walk(&child, rest)),
            None => true,
        }
    }
    #[test]
    fn dependencies_are_local_to_each_branch() {
        let p = Replay {
            pin: "v1",
            path: vec![],
            parent_nodes: None,
        };
        assert!(walk(&p, &["a", "b", "c", "d"]));
        assert!(walk(&p, &["a", "c", "d"]));
        assert!(!walk(&p, &["a", "b", "a"]));
        assert!(walk(&p, &["a", "b", "c", "d", "e"]));
        let child = p.enter("a", 3).unwrap();
        assert!(child.enter("b", 2).is_ok());
        assert!(child.enter("b", 3).is_err());
        assert!(child.enter("b", 4).is_err());
    }

    #[test]
    #[ignore = "live Lean comparison"]
    fn paths_match_lean() {
        let oracle = std::process::Command::new("lake")
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../lean-cbcl"))
            .args(["env", "lean", "--run", "ThreadWitnessOracle.lean", "paths"])
            .output()
            .unwrap();
        assert!(
            oracle.status.success(),
            "{}",
            String::from_utf8_lossy(&oracle.stderr)
        );
        let p = Replay {
            pin: "v1",
            path: vec![],
            parent_nodes: None,
        };
        let mut expected = oracle
            .stdout
            .into_iter()
            .filter(|c| !c.is_ascii_whitespace());
        let mut cases = 0;
        for len in 0..=5 {
            for code in 0..5usize.pow(len) {
                let roots = ["a", "b", "c", "d", "e"];
                let path: Vec<_> = (0..len).map(|i| roots[code / 5usize.pow(i) % 5]).collect();
                let actual = if walk(&p, &path) { b'V' } else { b'I' };
                assert_eq!(expected.next(), Some(actual), "path {path:?}");
                cases += 1;
            }
        }
        assert_eq!(cases, 3906);
        for parent_nodes in 1..=8 {
            let parent = p.enter("a", parent_nodes).unwrap();
            for nodes in 1..=9 {
                for root in ["a", "b"] {
                    let actual = if parent.enter(root, nodes).is_ok() {
                        b'V'
                    } else {
                        b'I'
                    };
                    assert_eq!(
                        expected.next(),
                        Some(actual),
                        "{root}: {parent_nodes} -> {nodes}"
                    );
                }
            }
        }
        assert!(expected.next().is_none());
    }
}
