//! Independent test adapters for the typed ABI and the shared binding oracle.
use cbcl_core::{
    sexpr::{Atom, SExpr},
    state::{ScalarType, Value},
    witness::{
        abi::{Input, Request},
        Verdict,
    },
};
cbcl_core::witness_adapter!(run);

pub fn run(req: Request) -> Verdict {
    let difference = req.name == "difference";
    if difference
        && (req.input_names != ["left", "right"]
            || req.declarations.len() != 1
            || req.declarations[0].to_string() != "(exclude right)")
    {
        return Verdict::Invalid;
    }
    let Some(call) = req.call else {
        return Verdict::Valid;
    };
    let sender =
        |key: &str| call.bindings.get("?sender") == Some(&SExpr::Atom(Atom::Symbol(key.into())));
    let contains = |name: &str| match &call.inputs[name] {
        Input::Literal(atoms) => atoms
            .iter()
            .any(|a| matches!(a,Atom::Symbol(k) if k == "@alice")),
        Input::Snapshot(ty, values) => {
            *ty == ScalarType::AgentKey
                && values
                    .iter()
                    .any(|v| matches!(v,Value::AgentKey(k) if k.0 == "@alice"))
        }
    };
    Verdict::check(match req.name.as_str() {
        "difference" => {
            sender("@alice") && call.inputs.len() == 2 && contains("left") && !contains("right")
        }
        "council" => {
            sender("@a") && call.subject == "@a" && req.goal.to_string() == "(authorised ?sender)"
        }
        "text" => {
            req.input_names == ["names"]
                && req.declarations.is_empty()
                && matches!(
            call.inputs.get("names"), Some(Input::Snapshot(ScalarType::Str, values)) if values == &[Value::Str("@a".into())])
        }
        _ => false,
    })
}
