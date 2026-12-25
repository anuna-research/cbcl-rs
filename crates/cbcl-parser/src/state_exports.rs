//! SPEC-019 R.7: the state-layer exports, as one implementation every
//! binding wraps (SPEC-010 REQ-002: a binding adds term translation and
//! crash containment, never semantics).
//!
//! Frames are S-expressions, like every other export; state, schema, and
//! rejections come back as canonical JSON (SPEC-019 R.3), a canonical act as
//! its wire text, and a self-address as `f1220<hex>`.
//!
//! ```text
//! (fold               <dialect> <thread> (acts (<signer> <message>) …))        → state JSON
//! (intend             <dialect> <thread> (acts …) <signer> <verb> (:k v …))    → canonical act
//! (verify-state-shape <dialect> <message>)                                     → "ok"
//! (state-schema       <dialect>)                                               → schema JSON
//! (may-send           <dialect> <thread> (acts …) <signer>)                    → JSON array of verbs
//! (frontier           <dialect> <thread> (acts …))                             → {"instance","frontier"}
//! (admit              <dialect> <thread> (acts …) (<signer> <message>))        → {"verdict":…}
//! (define …)                                                                   → f1220<hex>   (dialect_hash)
//! ```
//!
//! `<dialect>` is a `(define …)` or a `(dialects <ancestor>* <leaf>)` chain,
//! installed through the full R1–R7 pipeline by [`parse_and_install_dialect`];
//! the leaf is the dialect judged. Each act entry is the complete received
//! message with the signer the host authenticated; the cast is read from the
//! root among the acts and never supplied.

#![forbid(unsafe_code)]

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use cbcl_core::blame::ViolationError;
use cbcl_core::canonical::{dialect_hash, dialect_name};
use cbcl_core::dialect::{Dialect, DialectRegistry};
use cbcl_core::intend::{canonical_text, cast_of, intend, may_send, render_reject, Instance};
use cbcl_core::projection::verify_role_with_verifier;
use cbcl_core::protocol::{verify_causal, VerificationResult};
use cbcl_core::role::{AgentKey, Endpoint};
use cbcl_core::serializer::serialize;
use cbcl_core::sexpr::{Atom, SExpr};
use cbcl_core::state::{frontier, render_json, render_schema, state_schema, Act, Value};
use cbcl_core::store::{ContentHash, MessageStore, ThreadId};
use cbcl_core::witness::{self, Verifier};
#[cfg(feature = "witness")]
use cbcl_witness::{Evidence, NoProfiles, Profiles};

/// Parse a dialect S-expression, or a `(dialects <ancestor>* <leaf>)` chain,
/// and install each into a fresh registry through the full R1–R7 pipeline,
/// checking a declared `:hash` against the canonical hash of the installed
/// dialect. Ancestors and thread source dialects precede the leaf so
/// parent performatives and thread pins resolve before signing.
///
/// Shared by every binding's dialect-taking export so no caller can bypass
/// install-time well-formedness.
pub fn parse_and_install_dialect(dialect_sexpr: &SExpr) -> Result<DialectRegistry, String> {
    let forms: Vec<&SExpr> = match dialect_sexpr {
        SExpr::List(xs) if matches!(xs.first(), Some(SExpr::Atom(Atom::Symbol(s))) if s == "dialects") =>
        {
            if xs.len() < 2 {
                return Err(String::from(
                    "(dialects ...) must contain at least one (define ...) form",
                ));
            }
            xs[1..].iter().collect()
        }
        _ => alloc::vec![dialect_sexpr],
    };
    let mut registry = DialectRegistry::new();
    for form in &forms {
        let dialect = crate::parse_dialect_with_registry(form, &registry)
            .map_err(|e| format!("dialect parse error: {e}"))?;
        registry
            .install(dialect)
            .map_err(|e| format!("dialect verification failed: {e}"))?;
        // A declared `:hash` must be the canonical hash of what was installed;
        // blame attribution surfaces it, so an unchecked claim could mislabel
        // which dialect signed a verdict. Checked on every link of a chain.
        let installed = registry
            .get(registry.len() - 1)
            .ok_or_else(|| String::from("internal: just-installed dialect not found"))?;
        if let Some(claimed) = &installed.hash {
            let computed = dialect_hash(installed);
            if claimed != &computed {
                return Err(format!(
                    "dialect verification failed: declared :hash {claimed} does not match canonical hash {computed}"
                ));
            }
        }
    }
    Ok(registry)
}

fn leaf(registry: &DialectRegistry) -> Result<Dialect, String> {
    registry
        .iter()
        .last()
        .cloned()
        .ok_or_else(|| String::from("no dialect installed"))
}

fn atom_text(s: &SExpr, what: &str) -> Result<String, String> {
    match s {
        SExpr::Atom(Atom::Str(x)) | SExpr::Atom(Atom::Symbol(x)) => Ok(x.clone()),
        other => Err(format!("{what} must be a string or symbol, got {other}")),
    }
}

fn parse_frame(input: &str, head: &str) -> Result<Vec<SExpr>, String> {
    let sexpr = crate::parser::parse(input).map_err(|e| format!("parse error: {e}"))?;
    match sexpr {
        SExpr::List(items) if matches!(items.first(), Some(SExpr::Atom(Atom::Symbol(s))) if s == head) => {
            Ok(items[1..].to_vec())
        }
        _ => Err(format!("expected ({head} …)")),
    }
}

fn parse_acts(sexpr: &SExpr) -> Result<Vec<Act>, String> {
    let items = match sexpr {
        SExpr::List(items) if matches!(items.first(), Some(SExpr::Atom(Atom::Symbol(s))) if s == "acts") => {
            &items[1..]
        }
        _ => return Err(String::from("expected (acts (<signer> <message>) …)")),
    };
    let mut acts = Vec::new();
    for entry in items {
        let SExpr::List(pair) = entry else {
            return Err(String::from("an act entry is (<signer> <message>)"));
        };
        if pair.len() != 2 {
            return Err(String::from("an act entry is (<signer> <message>)"));
        }
        let signer = atom_text(&pair[0], "signer")?;
        let message =
            crate::parse_message(&pair[1]).map_err(|e| format!("message parse error: {e}"))?;
        acts.push(Act::from_message(message, &signer)?);
    }
    Ok(acts)
}

type InstanceFrame = (Dialect, ThreadId, Vec<Act>, Vec<SExpr>);

fn instance_frame(input: &str, head: &str) -> Result<InstanceFrame, String> {
    let items = parse_frame(input, head)?;
    if items.len() < 3 {
        return Err(format!("expected ({head} <dialect> <thread> (acts …) …)"));
    }
    let registry = parse_and_install_dialect(&items[0])?;
    let dialect = leaf(&registry)?;
    let thread = ThreadId(atom_text(&items[1], "thread")?);
    let acts = parse_acts(&items[2])?;
    Ok((dialect, thread, acts, items[3..].to_vec()))
}

/// `(fold <dialect> <thread> (acts …))` → the state as canonical JSON.
pub fn fold_str(input: &str) -> Result<String, String> {
    let (d, thread, acts, rest) = instance_frame(input, "fold")?;
    if !rest.is_empty() {
        return Err("fold takes dialect, thread and acts".into());
    }
    if d.state.is_none() {
        return Err("dialect has no state clause".into());
    }
    Ok(render_json(&cbcl_core::escrow::fold_instance(
        &d, &thread.0, &acts,
    )))
}

/// `(intend <dialect> <thread> (acts …) <signer> <verb> (:k v …))` → the
/// canonical act for the host to sign, or `Err` with a JSON rejection.
pub fn intend_str(input: &str) -> Result<String, String> {
    let (d, thread, acts, rest) = instance_frame(input, "intend")?;
    if rest.len() != 3 {
        return Err(String::from(
            "expected (intend <dialect> <thread> (acts …) <signer> <verb> (:k v …))",
        ));
    }
    let signer = AgentKey(atom_text(&rest[0], "signer")?);
    let verb = atom_text(&rest[1], "verb")?;
    let SExpr::List(kv) = &rest[2] else {
        return Err(String::from(
            "fields must be a list of :keyword value pairs",
        ));
    };
    let mut fields = BTreeMap::new();
    let mut i = 0;
    while i + 1 < kv.len() {
        if let SExpr::Atom(Atom::Keyword(k)) = &kv[i] {
            fields.insert(k.clone(), kv[i + 1].clone());
        }
        i += 2;
    }
    let inst = Instance::new(&d, thread, &acts)?;
    match intend(&inst, &signer, &verb, fields) {
        Ok(m) => Ok(canonical_text(&m)),
        Err(r) => Err(render_reject(&r)),
    }
}

/// `(verify-state-shape <dialect> <message>)` → `"ok"`, or `Err` with a
/// REQ-233 blame S-expression.
pub fn verify_state_shape_str(input: &str) -> Result<String, String> {
    let items = parse_frame(input, "verify-state-shape")?;
    if items.len() != 2 {
        return Err(String::from(
            "expected (verify-state-shape <dialect> <message>)",
        ));
    }
    let registry = parse_and_install_dialect(&items[0])?;
    let d = leaf(&registry)?;
    let message =
        crate::parse_message(&items[1]).map_err(|e| format!("message parse error: {e}"))?;
    match cbcl_core::r7::verify_state_shape(&d, &message) {
        Ok(()) => Ok(String::from("ok")),
        Err(v) => {
            let blame = ViolationError::from_shape_violation(&v, None, None, None)
                .with_dialect_context(
                    &d.name,
                    d.author.as_deref(),
                    d.hash.as_deref(),
                    message
                        .innermost_simple()
                        .and_then(|m| m.performative())
                        .map(|p| p.name()),
                );
            Err(serialize(&blame.to_sexpr()))
        }
    }
}

/// `(state-schema <dialect>)` → the schema as JSON.
pub fn state_schema_str(input: &str) -> Result<String, String> {
    let items = parse_frame(input, "state-schema")?;
    if items.len() != 1 {
        return Err(String::from("expected (state-schema <dialect>)"));
    }
    let registry = parse_and_install_dialect(&items[0])?;
    let d = leaf(&registry)?;
    let clause = d
        .state
        .as_ref()
        .ok_or_else(|| String::from("dialect has no state clause"))?;
    Ok(render_schema(&state_schema(clause, &d.shapes)))
}

/// `(may-send <dialect> <thread> (acts …) <signer>)` → a JSON array of verbs.
pub fn may_send_str(input: &str) -> Result<String, String> {
    let (d, thread, acts, rest) = instance_frame(input, "may-send")?;
    if rest.len() != 1 {
        return Err(String::from(
            "expected (may-send <dialect> <thread> (acts …) <signer>)",
        ));
    }
    let signer = AgentKey(atom_text(&rest[0], "signer")?);
    let inst = Instance::new(&d, thread, &acts)?;
    Ok(Value::Set(
        may_send(&inst, &signer)
            .into_iter()
            .map(Value::Str)
            .collect(),
    )
    .render())
}

/// `(frontier <dialect> <thread> (acts …))` → `{"instance":…,"frontier":[…]}`.
pub fn frontier_str(input: &str) -> Result<String, String> {
    let (d, thread, acts, _) = instance_frame(input, "frontier")?;
    let inst = Instance::new(&d, thread, &acts)?;
    let instance = match inst.instance_id() {
        Some(a) => Value::Str(String::from(a)),
        None => Value::Absent,
    };
    let f = Value::List(frontier(&acts).into_iter().map(Value::Str).collect());
    Ok(format!(
        "{{\"instance\":{},\"frontier\":{}}}",
        instance.render(),
        f.render()
    ))
}

/// One message's admission verdict against an accepted set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Admission {
    /// Shape-valid and causally valid against the accepted set.
    Accepted,
    /// Shape-valid; a predecessor it names is not yet accepted (retry as the
    /// set grows).
    Pending,
    /// Blamed on the sender, with the reason.
    Rejected(String),
}

/// Admission as a consumer runs it (SPEC-019 R.4; SPEC-002 R5; SPEC-014 R6):
/// the shape stage judges the message alone (R5 shape, R7 state shape); the
/// causal stage judges it against the accepted set of its thread, under the
/// cast when the thread has an accepted root, and is `Pending` while a
/// predecessor is missing. `accepted` is the accepted set so far; the caller
/// retries `Pending` messages as it grows. One implementation for every
/// binding and for the corpus runner, so the accepted set a consumer folds is
/// the one the corpus expects.
pub fn admit(d: &Dialect, thread: &ThreadId, accepted: &[Act], act: &Act) -> Admission {
    #[cfg(feature = "witness")]
    {
        admit_with_evidence(d, thread, accepted, act, &Evidence::default(), &NoProfiles)
    }
    #[cfg(not(feature = "witness"))]
    {
        admit_with_verifier(d, thread, accepted, act, &witness::Unavailable)
    }
}

/// Check a host-authenticated act with external evidence available for
/// replay. The host supplies the authenticated signer in `act.signer`.
#[cfg(feature = "witness")]
pub fn admit_with_evidence(
    d: &Dialect,
    thread: &ThreadId,
    accepted: &[Act],
    act: &Act,
    evidence: &Evidence,
    profiles: &dyn Profiles,
) -> Admission {
    admit_with_verifier(
        d,
        thread,
        accepted,
        act,
        &cbcl_witness::Policy { profiles, evidence },
    )
}

/// Verify an already authenticated candidate with the host's fixed interpreter.
/// This entry point also works without the reference policy feature.
pub fn admit_with_verifier(
    d: &Dialect,
    thread: &ThreadId,
    accepted: &[Act],
    act: &Act,
    verifier: &dyn Verifier,
) -> Admission {
    if witness::required(d)
        && (act
            .message
            .innermost_simple()
            .and_then(cbcl_core::message::Message::thread)
            != Some(&thread.0)
            || witness::signer(d, &act.message) != Some(act.signer.as_str()))
    {
        return Admission::Rejected("wrong witness signer or thread".into());
    }
    if let Err(reason) = act.validate_identity() {
        return Admission::Rejected(format!("act identity: {reason}"));
    }
    let Some(protocol) = d.causal_protocol.as_ref() else {
        return Admission::Rejected(String::from("dialect has no protocol clause"));
    };
    if let Err(v) = cbcl_core::r7::verify_state_shape(d, &act.message) {
        return Admission::Rejected(format!("state shape: {v}"));
    }
    for shape in d.shapes.iter().filter(|s| s.performative == act.verb) {
        if let Err(v) = shape.check(&SExpr::from(act.simple())) {
            return Admission::Rejected(format!("shape: {v}"));
        }
    }
    let inst = match Instance::new(d, thread.clone(), accepted) {
        Ok(i) => i,
        Err(e) => return Admission::Rejected(e),
    };
    let mut store = inst.store();
    store.append(
        ContentHash(act.address.clone()),
        thread.clone(),
        act.message.clone(),
    );
    let endpoint = Endpoint {
        role: String::new(),
        occupant: Some(AgentKey(act.signer.clone())),
    };
    let verdict = match (&inst.cast, inst.root) {
        (Some(cast), Some(root)) => verify_role_with_verifier(
            &act.message,
            &endpoint,
            d,
            cast,
            &store,
            thread,
            &ContentHash(root.address.clone()),
            verifier,
        ),
        _ if d.roles.is_empty() => verify_causal(
            &act.verb,
            act.simple().caused_by(),
            &store,
            protocol,
            thread,
        )
        .meet(
            witness::verify(
                d,
                &act.message,
                &Default::default(),
                &ContentHash(inst.instance_id().unwrap_or_default().into()),
                verifier,
            )
            .admission(),
        ),
        // A role-declaring dialect with no accepted root yet: only the root
        // itself, which carries its own cast, can be judged.
        _ if act.predecessors.is_empty() => match cast_of(&act.message, d) {
            Ok(cast) => verify_role_with_verifier(
                &act.message,
                &endpoint,
                d,
                &cast,
                &store,
                thread,
                &ContentHash(act.address.clone()),
                verifier,
            ),
            Err(e) => return Admission::Rejected(format!("root: {e}")),
        },
        _ => VerificationResult::Unknown,
    };
    match verdict {
        VerificationResult::Valid => Admission::Accepted,
        VerificationResult::Unknown => Admission::Pending,
        VerificationResult::Violation(v) => Admission::Rejected(format!("{v}")),
    }
}

/// `(admit <dialect> <thread> (acts …) (<signer> <message>))` → JSON
/// `{"verdict":"accepted"}`, `{"verdict":"pending"}`, or
/// `{"verdict":"rejected","reason":…}`. The acts are the accepted set so far.
pub fn admit_str(input: &str) -> Result<String, String> {
    let (d, thread, accepted, rest) = instance_frame(input, "admit")?;
    if rest.len() != 1 {
        return Err(String::from(
            "expected (admit <dialect> <thread> (acts …) (<signer> <message>))",
        ));
    }
    let one = SExpr::List(alloc::vec![
        SExpr::Atom(Atom::Symbol(String::from("acts"))),
        rest[0].clone(),
    ]);
    let mut acts = parse_acts(&one)?;
    let act = acts
        .pop()
        .ok_or_else(|| String::from("expected (<signer> <message>)"))?;
    Ok(match admit(&d, &thread, &accepted, &act) {
        Admission::Accepted => String::from("{\"verdict\":\"accepted\"}"),
        Admission::Pending => String::from("{\"verdict\":\"pending\"}"),
        Admission::Rejected(reason) => format!(
            "{{\"verdict\":\"rejected\",\"reason\":{}}}",
            Value::Str(reason).render()
        ),
    })
}

/// A `(define …)` or the leaf of a `(dialects …)` bundle → its self-addressed name `f1220<hex>` (SPEC-019 R.6).
pub fn dialect_hash_str(input: &str) -> Result<String, String> {
    let sexpr = crate::parser::parse(input).map_err(|e| format!("parse error: {e}"))?;
    if matches!(&sexpr, SExpr::List(xs) if xs.first().is_some_and(|h| h.is_symbol("dialects"))) {
        return Ok(dialect_name(&leaf(&parse_and_install_dialect(&sexpr)?)?));
    }
    let d = crate::parse_dialect(&sexpr).map_err(|e| format!("dialect parse error: {e}"))?;
    Ok(dialect_name(&d))
}

/// Pure escrow authorization, separate from `admit`. Both are required before
/// an external effect. Supplied history and signer identities must already be
/// authenticated by the host. A locally ready result does not rule out a fork
/// that a remote owner has withheld.
pub fn resource_check_str(input: &str) -> Result<String, String> {
    resource_check_value(input).map(|value| value.render())
}

/// The native result before JSON rendering, for hosts with limited integer precision.
pub fn resource_check_value(input: &str) -> Result<Value, String> {
    use cbcl_core::escrow::{self, Outcome};
    let (d, thread, accepted, rest) = instance_frame(input, "resource-check")?;
    if rest.len() != 1 {
        return Err("expected (resource-check dialect thread (acts ...) (signer message))".into());
    }
    let one = SExpr::List(alloc::vec![
        SExpr::Atom(Atom::Symbol("acts".into())),
        rest[0].clone()
    ]);
    let candidate = parse_acts(&one)?.pop().ok_or("missing candidate")?;
    let (_, c) = escrow::rule_for(&d, &candidate.verb)
        .ok_or("candidate is not a bounded-counter operation")?;
    let rejected = |reason: String, evidence: Vec<String>| {
        Value::Map(alloc::vec![
            (Value::Str("status".into()), Value::Str("rejected".into())),
            (Value::Str("reason".into()), Value::Str(reason)),
            (
                Value::Str("evidence".into()),
                Value::List(evidence.into_iter().map(Value::Str).collect())
            )
        ])
    };
    match escrow::observe_in(&d, &thread.0, c, &accepted) {
        Outcome::Ready(_) => {}
        other => return Ok(other.value()),
    }
    if candidate.simple().thread() != Some(thread.0.as_str()) {
        return Ok(rejected(
            "candidate thread mismatch".into(),
            alloc::vec![candidate.address.clone()],
        ));
    }
    if let Err(e) = cbcl_core::r7::verify_state_shape(&d, &candidate.message) {
        return Ok(rejected(
            e.to_string(),
            alloc::vec![candidate.address.clone()],
        ));
    }
    for shape in d.shapes.iter().filter(|s| s.performative == candidate.verb) {
        if let Err(e) = shape.check(&SExpr::from(candidate.simple())) {
            return Ok(rejected(
                e.to_string(),
                alloc::vec![candidate.address.clone()],
            ));
        }
    }
    let mut with = accepted.clone();
    with.push(candidate);
    Ok(match escrow::observe_in(&d, &thread.0, c, &with) {
        Outcome::Fault { reason, evidence } => rejected(reason, evidence),
        other => other.value(),
    })
}
