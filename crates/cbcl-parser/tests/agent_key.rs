use cbcl_core::{
    canonical::dialect_hash,
    contracts::DEFAULT_WORK,
    r7::verify_state_shape,
    role::AgentKey,
    shape::TypeConstraint,
    state::{fold, render_json, render_schema, state_schema, Act, Value},
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_witness::state_snapshot;

const REGISTRY: &str = r#"(define registry (cbcl) @bank
    (:state-bounds (max-string 6))
    (extend issue (to who) (tell to :who who))
    (shape issue (require :who agent-key))
    (protocol (then begin issue))
    (state (issuers (set-union issue :who))
           (threshold eligible issuers (member @alice))
           (threshold text issuers (member "@alice"))))"#;

fn issue(who: &str) -> Act {
    let message = parse_message(
        &parse(&format!(
            "(lang registry (issue @room :thread season :caused-by begin :who {who}))"
        ))
        .unwrap(),
    )
    .unwrap();
    Act::from_message(message, "@bank").unwrap()
}

#[test]
fn key_identity_is_lexical_and_bounded() {
    let tc = TypeConstraint::from_str("agent-key").unwrap();
    assert_eq!(tc, TypeConstraint::AgentKey);
    assert_eq!(tc.to_string(), "agent-key");
    for good in ["@alice", "@a.b/c", "@9", "@a-1_+!?"] {
        assert!(tc.check(&parse(good).unwrap(), DEFAULT_WORK).is_ok());
    }
    for bad in ["@", "\"@alice\"", "alice", ":alice", "123", "#t", "(@a)"] {
        assert!(
            tc.check(&parse(bad).unwrap(), DEFAULT_WORK).is_err(),
            "{bad}"
        );
    }
    assert!(!AgentKey::is_identifier("@a b"));
    let reg = parse_and_install_dialect(&parse(REGISTRY).unwrap()).unwrap();
    let d = reg.get(1).unwrap();
    for bad in ["@", "\"@alice\"", "alice", "@longer"] {
        let a = issue(bad);
        assert!(verify_state_shape(d, &a.message).is_err(), "{bad}");
        assert!(state_snapshot(d, "season", &[a], "issuers").is_err());
    }
    assert!(
        parse_and_install_dialect(&parse(&REGISTRY.replace("agent-key", "symbol")).unwrap())
            .is_err()
    );
}

#[test]
fn schema_fold_and_thresholds_keep_keys_distinct_from_text() {
    let reg = parse_and_install_dialect(&parse(REGISTRY).unwrap()).unwrap();
    let d = reg.get(1).unwrap();
    let text = parse_and_install_dialect(&parse(&REGISTRY.replace("agent-key", "string")).unwrap())
        .unwrap();
    assert_ne!(dialect_hash(d), dialect_hash(text.get(1).unwrap()));
    let clause = d.state.as_ref().unwrap();
    let schema: serde_json::Value =
        serde_json::from_str(&render_schema(&state_schema(clause, &d.shapes))).unwrap();
    assert_eq!(schema["issuers"]["of"], "agent-key");
    let a = issue("@alice");
    verify_state_shape(d, &a.message).unwrap();
    let result = fold(clause, d.causal_protocol.as_ref(), &[a.clone(), a]);
    assert_eq!(
        result[0].1,
        Value::Set(vec![Value::AgentKey(AgentKey("@alice".into()))])
    );
    let json: serde_json::Value = serde_json::from_str(&render_json(&result)).unwrap();
    assert_eq!(json["issuers"], serde_json::json!([{"agent-key":"@alice"}]));
    assert_eq!(json["eligible"]["status"], "reached");
    assert_eq!(json["text"]["status"], "pending");
    let list = Value::from_sexpr(&parse(r#"(@alice "@alice")"#).unwrap());
    assert_eq!(list.render(), r#"[{"agent-key":"@alice"},"@alice"]"#);
}
