//! Execute the exact poll transcript published in the Internet-Draft.
use cbcl_parser::state_exports::{admit_str, fold_str};

#[test]
fn poll_transcript_admits_and_folds_to_documented_state() {
    let draft = include_str!("../../../IETF/draft-oconnor-cbcl.md");
    let section = draft.split_once("{#state-poll-example}").unwrap().1;
    let mut blocks = section.split("~~~").skip(1).step_by(2);
    let dialect = blocks.next().unwrap().trim();
    let transcript = blocks.next().unwrap().trim();
    let expected: serde_json::Value =
        serde_json::from_str(blocks.next().unwrap().trim_start_matches("json")).unwrap();
    let mut accepted = Vec::new();
    let messages: Vec<_> = transcript.split("\n\n").collect();
    let signers = ["@aria", "@bo", "@bo", "@cy", "@dan"];
    assert_eq!(signers.len(), messages.len());
    for (signer, message) in signers.into_iter().zip(messages) {
        let act = format!("({signer} {message})");
        let request = format!("(admit {dialect} v1 (acts {}) {act})", accepted.join(" "));
        assert_eq!(admit_str(&request).unwrap(), r#"{"verdict":"accepted"}"#);
        accepted.push(act);
    }
    for _ in 0..2 {
        let request = format!("(fold {dialect} v1 (acts {}))", accepted.join(" "));
        let state: serde_json::Value = serde_json::from_str(&fold_str(&request).unwrap()).unwrap();
        assert_eq!(state, expected);
        accepted.reverse();
    }
}
