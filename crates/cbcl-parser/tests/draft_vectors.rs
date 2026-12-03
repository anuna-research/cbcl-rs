use cbcl_core::{canonical::canonical_encode, state::wire_address};
use cbcl_parser::{message_parser::parse_message, parse};
use serde_json::Value;

#[test]
fn published_interoperability_vectors() {
    let draft = include_str!("../../../IETF/draft-oconnor-cbcl.md");
    let appendix = draft.split_once("{#test-vectors}").unwrap().1;
    let cases = appendix
        .split_once("~~~\n")
        .unwrap()
        .1
        .split_once("~~~")
        .unwrap()
        .0;
    let vectors: Vec<Value> = serde_json::from_str(cases).unwrap();
    assert!(!vectors.is_empty());
    for case in vectors {
        let input = case["input"].as_str().unwrap();
        let parsed = parse(input);
        if case["reject"] == true {
            assert!(parsed.is_err(), "{input}");
            continue;
        }
        let expr = parsed.unwrap();
        let hex: String = canonical_encode(&expr)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(hex, case["hex"].as_str().unwrap(), "{input}");
        if let Some(expected) = case["address"].as_str() {
            assert_eq!(wire_address(&parse_message(&expr).unwrap()), expected);
        }
    }
}
