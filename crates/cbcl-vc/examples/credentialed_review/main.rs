//! Replay each decision independently against a fixed nomination. The JSON fixture
//! supplies the trusted editor for this demo. A host pins it independently.
mod transport;
use cbcl_core::admission::AdmissionMonitor;
use cbcl_core::{
    admission::{AdmissionError, AdmissionState},
    canonical::dialect_hash,
    dialect::Dialect,
    message::Message,
    role::Endpoint,
    sexpr::SExpr,
    witness::{statement, Scope},
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_vc::{Researcher, SAME_KEY_PROFILE};
use cbcl_witness_wasm::{InspectionError, LanguageModule};
use serde_json::Value;
use transport::Transport;

#[cfg(test)]
#[path = "../../tests/common/mod.rs"]
mod common;
#[cfg(test)]
mod vectors;

const GOLDEN: &str = include_str!("../../vectors/credentialed-review.json");

const SOURCE: &str = include_str!("../credentialed-review.cbcl");

fn install(text: &str) -> Dialect {
    let source = parse(text).unwrap();
    parse_and_install_dialect(&source)
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn message(text: &str) -> Message {
    parse_message(&parse(text).unwrap()).unwrap()
}

fn transport<'a>(d: &'a Dialect, v: &'a Value, case: &'a Value) -> Transport<'a> {
    Transport {
        dialect: d,
        editor: v["editor"].as_str().unwrap(),
        root_signature: v["root"]["signature"].as_str().unwrap(),
        review_signature: case["signature"].as_str().unwrap(),
    }
}

fn replay(d: &Dialect, v: &Value, case: &Value) -> Result<AdmissionState, AdmissionError> {
    replay_with(d, v, case, Researcher)
}

fn replay_with(
    d: &Dialect,
    v: &Value,
    case: &Value,
    verifier: impl cbcl_core::witness::Verifier,
) -> Result<AdmissionState, AdmissionError> {
    assert_eq!(v["dialect"], dialect_hash(d));
    let root = &v["root"];
    let gate = transport(d, v, case);
    let mut monitor = AdmissionMonitor::with_verifier(
        d.clone(),
        Endpoint {
            role: "editor".into(),
            occupant: None,
        },
        message(root["message"].as_str().unwrap()),
        gate,
        verifier,
    )
    .unwrap();
    assert_eq!(monitor.step().unwrap().state, AdmissionState::Accepted);
    assert_eq!(root["address"], monitor.root().0);
    assert_eq!(monitor.cast().singleton["editor"].0, v["editor"]);
    assert_eq!(monitor.cast().singleton["reviewer"].0, v["reviewer"]);

    let act = message(case["message"].as_str().unwrap());
    let hash = monitor.receive(act.clone())?;
    assert_eq!(case["address"], hash.0);
    assert_eq!(
        case["challenge"],
        statement(d, &act, monitor.root(), Scope::Act).unwrap()
    );
    Ok(monitor.step().unwrap().state)
}

fn module() -> &'static LanguageModule {
    Researcher::module(SAME_KEY_PROFILE).expect("bundled same-key package")
}

fn inspect(d: &Dialect, form: &str) -> Result<SExpr, String> {
    let expr = parse(form).map_err(|e| e.to_string())?;
    module()
        .inspect(d, Some("review"), &expr)
        .map_err(|e| match e {
            InspectionError::Diagnostic(message) => message,
            _ => format!("{e:?}"),
        })
}

fn main() -> Result<(), String> {
    let d = install(SOURCE);
    if let Some(form) = std::env::args().nth(1) {
        println!("{}", inspect(&d, &form)?);
        return Ok(());
    }
    let v: Value = serde_json::from_str(GOLDEN).unwrap();
    for case in v["reviews"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        match replay(&d, &v, case) {
            Ok(after) => println!("{name}   {after:?}"),
            Err(AdmissionError::Authentication(_)) => println!("{name}   Authentication failed"),
            Err(e) => panic!("unexpected review error {e:?}"),
        }
    }
    Ok(())
}
