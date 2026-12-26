//! Browser demo of the journal dialect. The signing keys are public test seeds.
//! Only the journal's witness expression varies. The actor roles, review shape
//! and conversation are fixed so replay always has the same two endpoints.
#![forbid(unsafe_code)]

#[path = "../../tests/common/mod.rs"]
#[allow(dead_code)]
mod common;
#[path = "../credentialed_review/transport.rs"]
mod transport;

use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    admission::{AdmissionMonitor, AdmissionState},
    canonical::{canonical_encode, dialect_hash},
    dialect::Dialect,
    message::Message,
    protocol::CausalViolation,
    role::Endpoint,
    sexpr::SExpr,
    state::wire_address,
    witness::{obligations, Expression, Request, Verdict, Verifier},
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_vc::{Researcher, SAME_KEY_PROFILE};
use common::{issue, multikey, Case};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use std::cell::RefCell;
use transport::Transport;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;

const COMPOSED: &str = include_str!("../composed-review.cbcl");
const SINGLE: &str = include_str!("../credentialed-review.cbcl");

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub fn example(composed: bool) -> String {
    if composed { COMPOSED } else { SINGLE }.into()
}

fn install(source: &str) -> Result<Dialect, String> {
    if source.len() > 16384 {
        return Err("Use a journal dialect of at most 16 KiB.".into());
    }
    let expr = parse(source).map_err(|e| e.to_string())?;
    let template = parse(SINGLE).expect("bundled journal");
    let SExpr::List(template) = template else {
        unreachable!()
    };
    let header = &template[..template.len() - 1];
    if !matches!(&expr, SExpr::List(xs) if xs.len() == template.len() && xs.starts_with(header)) {
        return Err(
            "Keep the journal header and change only the (witness review …) clause.".into(),
        );
    }
    let registry = parse_and_install_dialect(&expr)?;
    let d = registry.get(1).ok_or("Expected a journal definition.")?;
    if !obligations(d)?.contains_key(&Some("review")) {
        return Err("This demo needs a witness for review.".into());
    }
    Ok(d.clone())
}

struct Envelope {
    message: Message,
    signature: String,
}

impl Envelope {
    fn sign(text: &str, key: &SigningKey) -> Result<Self, String> {
        let message = parse_message(&parse(text).map_err(|e| e.to_string())?)?;
        let bytes = canonical_encode(&SExpr::from(&message));
        Ok(Self {
            message,
            signature: B64.encode(key.sign(&bytes).to_bytes()),
        })
    }

    fn export(&self) -> Value {
        json!({
            "message": SExpr::from(&self.message).to_string(),
            "address": wire_address(&self.message),
            "signature": self.signature,
        })
    }
}

/// The dialect assigns meaning to each call. Supply the selected credential
/// to every same-key call, including repeated checks with different policies.
fn attachment(expr: &Expression<'_>, token: &str) -> String {
    match expr {
        Expression::Lang(call) if call.language == SAME_KEY_PROFILE => format!(r#""{token}""#),
        Expression::Lang(_) => "()".into(),
        Expression::And(children) | Expression::Or(children) => {
            let items: Vec<_> = children.iter().map(|x| attachment(x, token)).collect();
            format!("({})", items.join(" "))
        }
    }
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Review {
    dialect: Dialect,
    editor: String,
    root: Envelope,
    act: Envelope,
    pins: Vec<String>,
}

/// Freeze the signed bytes once, independently of which modules are available.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub fn sign(source: &str, org: &str, scenario: &str) -> Result<Review, String> {
    let dialect = install(source)?;
    let rules = obligations(&dialect)?;
    let expr = &rules[&Some("review")];
    let pins = expr.leaves().map(|call| call.pin.to_owned()).collect();
    if !matches!(org, "Sydney" | "Melbourne") {
        return Err("Choose a demo organisation.".into());
    }
    let editor_key = SigningKey::from_bytes(&[1; 32]);
    let reviewer_key = SigningKey::from_bytes(&[2; 32]);
    let editor = format!("@{}", multikey(&editor_key));
    let reviewer = format!("@{}", multikey(&reviewer_key));
    let case = match scenario {
        "second" => Case::WrongIssuer, // Issuer B in the composed journal
        "valid" | "holder" => Case::Good,
        "expired" => Case::Expired,
        "signature" => Case::BadSignature,
        "accreditation" => Case::Unaccredited,
        _ => return Err("Choose a demo credential.".into()),
    };
    let holder = if scenario == "holder" {
        &editor_key
    } else {
        &reviewer_key
    };
    let token = issue(holder, org, None, case);
    let proof = attachment(expr, &token);
    let hash = dialect_hash(&dialect);
    let root = Envelope::sign(
        &format!(
            r#"(with-roles ((editor {editor}) (reviewer {reviewer})) :dialect "{hash}" (signed {editor} (hello :thread "paper-42" :caused-by begin)))"#
        ),
        &editor_key,
    )?;
    let parent = wire_address(&root.message);
    let act = Envelope::sign(
        &format!(
            r#"(signed {reviewer} (lang journal (review {editor} "accept" :organisation "{org}" :thread "paper-42" :caused-by "{parent}" :witness {proof})))"#
        ),
        &reviewer_key,
    )?;
    Ok(Review {
        dialect,
        editor,
        root,
        act,
        pins,
    })
}

// The trace observes real dispatch. CBCL owns short-circuiting and admission.
struct Trace<'a> {
    panel: bool,
    credential: bool,
    calls: &'a RefCell<Vec<Value>>,
}

impl Verifier for Trace<'_> {
    fn verify(&self, request: &Request<'_>) -> Verdict {
        let call = request.obligation;
        let package = [
            self.panel.then(cbcl_spindle::module),
            self.credential
                .then(|| Researcher::module(SAME_KEY_PROFILE).unwrap()),
        ]
        .into_iter()
        .flatten()
        .find(|m| m.semantics() == call.pin);
        let (result, reason) = match package {
            Some(module) => module.explain(request),
            None => (Verdict::Unknown, Some("The pinned package is unavailable.")),
        };
        let policy: Vec<_> = call.policy.iter().map(ToString::to_string).collect();
        self.calls.borrow_mut().push(json!({
            "language": call.language, "pin": call.pin, "policy": policy.join(" "),
            "verdict": format!("{result:?}"), "reason": reason,
        }));
        result
    }
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Review {
    pub fn messages(&self) -> String {
        json!({"hash": dialect_hash(&self.dialect), "root": self.root.export(), "review": self.act.export()}).to_string()
    }

    pub fn replay(&self, panel: bool, credential: bool) -> Result<String, String> {
        let calls = RefCell::new(Vec::new());
        let gate = Transport {
            dialect: &self.dialect,
            editor: &self.editor,
            root_signature: &self.root.signature,
            review_signature: &self.act.signature,
        };
        let mut monitor = AdmissionMonitor::with_verifier(
            self.dialect.clone(),
            Endpoint {
                role: "editor".into(),
                occupant: None,
            },
            self.root.message.clone(),
            gate,
            Trace {
                panel,
                credential,
                calls: &calls,
            },
        )
        .map_err(|e| format!("Nomination failed. {e:?}"))?;
        if !matches!(
            monitor.step().map(|e| e.state),
            Some(AdmissionState::Accepted)
        ) {
            return Err("The editor's nomination was not accepted.".into());
        }
        monitor
            .receive(self.act.message.clone())
            .map_err(|e| format!("Review failed. {e:?}"))?;
        let verdict = match monitor.step().ok_or("No queued review.")?.state {
            AdmissionState::Accepted => Verdict::Valid,
            AdmissionState::Pending => Verdict::Unknown,
            AdmissionState::Rejected(CausalViolation::Witness { .. }) => Verdict::Invalid,
            AdmissionState::Rejected(reason) => return Err(format!("Review failed. {reason:?}")),
        };
        // Report the entire declaration, including short-circuited branches.
        let uses = |pin: &str| self.pins.iter().any(|p| p == pin);
        Ok(json!({
            "verdict": format!("{verdict:?}"), "calls": calls.into_inner(), "count": self.pins.len(),
            "usesPanel": uses(cbcl_spindle::module().semantics()),
            "usesCredential": uses(Researcher::module(SAME_KEY_PROFILE).unwrap().semantics()),
        }).to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(review: &Review, panel: bool, vc: bool) -> Value {
        serde_json::from_str(&review.replay(panel, vc).unwrap()).unwrap()
    }

    #[test]
    fn replay_uses_the_same_envelopes() {
        let mut review = sign(COMPOSED, "Sydney", "valid").unwrap();
        let original = review.messages();
        for (panel, vc) in [(true, false), (false, true), (false, false)] {
            assert_eq!(run(&review, panel, vc)["verdict"], "Unknown");
        }
        let accepted = run(&review, true, true);
        assert_eq!(accepted["verdict"], "Valid");
        assert_eq!(accepted["calls"].as_array().unwrap().len(), 2);
        assert_eq!(original, review.messages());
        review.act.signature = review.root.signature.clone();
        assert!(review
            .replay(true, true)
            .unwrap_err()
            .contains("Authentication"));
    }

    #[test]
    fn dialect_selects_verifiers_and_issuer_policies() {
        let a = common::did(&SigningKey::from_bytes(&[11; 32]));
        let b = common::did(&SigningKey::from_bytes(&[99; 32]));
        let swapped = COMPOSED
            .replace(&a, "TEMP")
            .replace(&b, &a)
            .replace("TEMP", &b);
        for (scenario, count) in [("valid", 3), ("second", 2)] {
            let review = sign(&swapped, "Sydney", scenario).unwrap();
            let trace = run(&review, true, true);
            assert_eq!(trace["verdict"], "Valid");
            assert_eq!(trace["calls"].as_array().unwrap().len(), count);
            assert_eq!(trace["calls"][count - 1]["verdict"], "Valid");
            assert_eq!(run(&review, true, false)["verdict"], "Unknown");
        }
        // Each policy gets the same evidence, even when both require A.
        let both = COMPOSED.replace(&b, &a).replace("(or\n", "(and\n");
        let review = sign(&both, "Sydney", "valid").unwrap();
        let trace = run(&review, true, true);
        assert_eq!(trace["verdict"], "Valid");
        assert_eq!(trace["calls"].as_array().unwrap().len(), 3);
        let vc = Researcher::module(SAME_KEY_PROFILE).unwrap().semantics();
        let missing = SINGLE.replace(vc, &format!("f1220{}", "0".repeat(64)));
        let trace = run(&sign(&missing, "Sydney", "valid").unwrap(), true, true);
        assert_eq!(trace["verdict"], "Unknown");
        assert_eq!(trace["usesPanel"], false);
        assert_eq!(trace["usesCredential"], false);
    }

    #[test]
    fn actual_policy_and_evidence_drive_admission() {
        for scenario in ["holder", "expired", "signature", "accreditation"] {
            let review = sign(COMPOSED, "Sydney", scenario).unwrap();
            assert_eq!(run(&review, true, true)["verdict"], "Invalid");
            assert_eq!(run(&review, false, true)["verdict"], "Invalid");
        }
        let alternate = sign(COMPOSED, "Sydney", "second").unwrap();
        let trace = run(&alternate, true, true);
        assert_eq!(trace["verdict"], "Valid");
        assert_eq!(trace["calls"][2]["verdict"], "Valid");
        let single = sign(SINGLE, "Sydney", "second").unwrap();
        assert_eq!(run(&single, true, true)["verdict"], "Invalid");
        let outsider = sign(COMPOSED, "Melbourne", "valid").unwrap();
        assert_eq!(run(&outsider, true, true)["verdict"], "Unknown");
        let changed = COMPOSED.replace("(and", "(or");
        let relaxed = sign(&changed, "Melbourne", "valid").unwrap();
        assert_eq!(run(&relaxed, true, true)["verdict"], "Valid");
        let cutoff = SINGLE.replace("2026-07-01", "2027-01-01");
        assert_eq!(
            run(&sign(&cutoff, "Sydney", "valid").unwrap(), false, true)["verdict"],
            "Invalid"
        );
        assert!(sign("(not-a-journal)", "Sydney", "valid").is_err());
    }
}
