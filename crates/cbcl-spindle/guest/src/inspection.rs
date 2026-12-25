//! Operator help is part of the same content-addressed package as the engine.
use crate::policy::Policy;
use cbcl_core::sexpr::SExpr;
use cbcl_witness_wasm::inspection::{CheckContext, DescribeContext, Description};

const TOPICS: &[(&str, &str)] = &[
    ("describe", "(describe) lists topics. (describe operator) explains one operator."),
    ("check", "(check) validates this target's policy, scopes and declared types without running inference."),
    ("verify", "(verify declaration ... literal) asks whether the final literal follows. Send :witness (). Only unopposed positive support is valid. Refutation or opposition is invalid. Otherwise the answer is unknown."),
    ("query", "A final (query literal) after declarations is equivalent to a verify call. Only the goal reads the request. Rule variables are local."),
    ("context", "?signer is the authenticated symbol. Acts also expose ?recipient for a single address, ?thread as text and ?name for :name. Use ?field.recipient for :recipient. Missing or ill-typed inputs invalidate the witness."),
    ("predicate", "(predicate name ((arg sort) ...)) declares argument sorts. Use symbol, integer, string, bool, keyword, decimal, float or any. The default any preserves atom types."),
    ("given", "(given literal) asserts a ground fact in this policy."),
    ("always", "(always label premise conclusion) is a strict rule."),
    ("normally", "(normally label premise conclusion) is a defeasible rule. Opposing conclusions and priorities can defeat it."),
    ("except", "(except label premise conclusion) is a defeater. It can block the opposite without proving its own conclusion."),
    ("prefer", "(prefer stronger weaker) gives the first rule priority over the second. Priorities must be acyclic."),
    ("and", "(and premise ...) requires all the premises of a rule."),
    ("not", "(not literal) is explicit negation. Failure to prove a literal does not prove its negation."),
    ("may", "(may literal) expresses permission. A proved prohibition opposes permission."),
    ("must", "(must literal) expresses obligation."),
    ("forbidden", "(forbidden literal) expresses prohibition."),
];

pub fn describe(ctx: &DescribeContext, topic: Option<&str>) -> Result<Description, String> {
    if ctx.name != "spindle" {
        return Err("expected lang spindle".into());
    }
    let entries: Description = TOPICS
        .iter()
        .filter(|(name, _)| topic.is_none_or(|t| t == *name))
        .map(|&(name, help)| (name.into(), help.into()))
        .collect();
    if entries.is_empty() {
        return Err(format!(
            "unknown Spindle topic {}",
            topic.unwrap_or_default()
        ));
    }
    Ok(entries)
}

pub fn check(ctx: &CheckContext, policy: &[SExpr]) -> Result<(), String> {
    Policy::parse(&ctx.language.name, policy)?.check(ctx)
}
