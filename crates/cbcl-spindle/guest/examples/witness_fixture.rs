//! Small verifier shared by the parser and quorum tests.
use cbcl_core::sexpr::{Atom, SExpr};
use cbcl_witness_wasm::{abi::Request, Verdict};
cbcl_witness_wasm::witness_adapter!(run);

pub fn run(r: Request) -> Verdict {
    if r.evidence.is_symbol("unknown") {
        return Verdict::Unknown;
    }
    let fields = cbcl_core::state::keyword_fields(&r.simple);
    Verdict::check(match r.name.as_str() {
        "fixture" => r.signer == "@a" && r.evidence == SExpr::Atom(Atom::Str(r.statement)),
        "holders" => r
            .cast
            .indexed
            .get("holder")
            .is_some_and(|set| set.len() == 3),
        "coin" => fields.get("name") == Some(&SExpr::Atom(Atom::Str("Example Coin".into()))),
        "permit-v1" => {
            let Some(SExpr::Atom(Atom::Num(amount))) = fields.get("amount") else {
                return Verdict::Invalid;
            };
            r.signer == "@treasury"
                && r.evidence
                    == SExpr::List(vec![
                        SExpr::Atom(Atom::Str(r.statement)),
                        SExpr::Atom(Atom::Num(*amount)),
                    ])
        }
        _ => false,
    })
}
