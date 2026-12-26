use super::*;
use cbcl_core::multihash;
const MEMBER: &str = "(member issuers ?signer)";

fn registry() -> Registry {
    issue(SOURCE, &SigningKey::from_bytes(&[7; 32]), "@alice", "")
}
fn replay(d: &Dialect, actor: &str, source: &Registry) -> Verdict {
    match mint(d, actor, &source.root, &source.data) {
        Admission::Accepted => Verdict::Valid,
        Admission::Rejected(_) => Verdict::Invalid,
        Admission::Pending => Verdict::Unknown,
    }
}
fn decision(source: &Registry, query: &str) -> Verdict {
    let d = install(&treasury(source, &selected(source), query));
    replay(&d, "@alice", source)
}
fn require(source: &Registry, pin: &str, proof: &SExpr) -> Registry {
    require_for(source, pin, proof, "@alice")
}
fn require_for(source: &Registry, pin: &str, proof: &SExpr, who: &str) -> Registry {
    let witness = format!(
        r#"(witness accredit
      (lang cbcl :pin "{pin}" (verify (dialect "{}") (root "{}") (member issuers ?signer))))"#,
        source.dialect, source.root
    );
    issue(
        &SOURCE.replace("(state", &format!("{witness}\n(state")),
        &SigningKey::from_bytes(&[7; 32]),
        who,
        &format!(":witness {proof}"),
    )
}

#[test]
fn signed_transcript() {
    let r = registry();
    let example = include_str!("../treasury.cbcl");
    assert_eq!(
        parse(&treasury(&r, &selected(&r), MEMBER)).unwrap(),
        parse(example).unwrap()
    );
    let d = install(example);
    assert!(module()
        .describe(&d, Some("mint"), Some("root"))
        .unwrap()
        .to_string()
        .contains("signed-by"));
    assert!(module().check(&d, Some("mint")).is_ok());
    assert_eq!(replay(&d, "@alice", &r), Verdict::Valid);
    assert_eq!(replay(&d, "@bob", &r), Verdict::Invalid);
    assert_eq!(
        decision(&r, "(exists (accredit :who ?signer))"),
        Verdict::Valid
    );
    assert_eq!(decision(&r, "(= (value issued) 1)"), Verdict::Valid);
    assert_eq!(decision(&r, "(= (value issued) 2)"), Verdict::Invalid);
    assert_eq!(
        decision(&r, r#"(member issuers "@alice")"#),
        Verdict::Invalid
    );
    assert_eq!(
        decision(&r, r#"(exists (accredit :who "@alice"))"#),
        Verdict::Invalid
    );
    assert_eq!(decision(&r, "(member nowhere ?signer)"), Verdict::Invalid);
}
#[test]
fn substitution() {
    let r = registry();
    let mut other = issue(SOURCE, &SigningKey::from_bytes(&[9; 32]), "@alice", "");
    let d = install(&treasury(&r, &selected(&r), MEMBER));
    assert_eq!(replay(&d, "@alice", &other), Verdict::Invalid);
    let fixed = install(&treasury(&r, &format!(r#""{}""#, r.root), MEMBER));
    assert_eq!(replay(&fixed, "@alice", &r), Verdict::Valid);
    assert_eq!(replay(&fixed, "@alice", &other), Verdict::Invalid);
    other.root = r.root.clone();
    assert_eq!(replay(&d, "@alice", &other), Verdict::Invalid);
    let changed = issue(
        &SOURCE.replace("issued", "different"),
        &SigningKey::from_bytes(&[7; 32]),
        "@alice",
        "",
    );
    assert_ne!(changed.dialect, r.dialect);
    assert_eq!(replay(&d, "@alice", &changed), Verdict::Invalid);
    for bad in [":registry", ":sender", ":witness", ":thread", r#""season""#] {
        let selector = if bad == ":registry" {
            bad.into()
        } else {
            format!("{bad} (signed-by {})", r.authority)
        };
        let d = install(&treasury(&r, &selector, MEMBER));
        assert!(module().check(&d, Some("mint")).is_err());
        assert_eq!(replay(&d, "@alice", &r), Verdict::Invalid)
    }
}
#[test]
fn transcript_integrity() {
    let mut r = registry();
    let d = install(&treasury(&r, &selected(&r), MEMBER));
    let data = r.data.to_string();
    r.data = parse(&data.replace("@alice", "@bob")).unwrap();
    assert_eq!(replay(&d, "@bob", &r), Verdict::Invalid);
    r.data = parse(&data).unwrap();
    let SExpr::List(xs) = &mut r.data else {
        unreachable!()
    };
    xs.push(xs[3].clone());
    assert_eq!(replay(&d, "@alice", &r), Verdict::Invalid);
    let SExpr::List(xs) = &mut r.data else {
        unreachable!()
    };
    xs.truncate(3);
    assert_eq!(replay(&d, "@alice", &r), Verdict::Invalid);
    r.data = parse("()").unwrap();
    assert_eq!(replay(&d, "@alice", &r), Verdict::Unknown);
    r.data = parse("(transcript bogus)").unwrap();
    assert_eq!(replay(&d, "@alice", &r), Verdict::Invalid);
}

#[test]
fn five_inline_sources_share_one_verifier_budget() {
    let key = SigningKey::from_bytes(&[7; 32]);
    let who = actor(&key);
    let mut source = issue(SOURCE, &key, &who, "");
    for _ in 0..4 {
        source = require_for(&source, module().semantics(), &source.data, &who);
    }
    let d = install(&treasury(&source, &selected(&source), MEMBER));
    assert_eq!(replay(&d, &who, &source), Verdict::Valid);
}

#[test]
fn nested_replay() {
    let key = SigningKey::from_bytes(&[7; 32]);
    let source = issue(SOURCE, &key, &actor(&key), "");
    let pin = module().semantics();
    let good = require(&source, pin, &source.data);
    assert_eq!(decision(&good, MEMBER), Verdict::Valid);
    let missing = require(&source, pin, &parse("()").unwrap());
    assert_eq!(decision(&missing, MEMBER), Verdict::Unknown);
    let other_pin = require(&source, &multihash::encode(&[42; 32]), &source.data);
    assert_eq!(decision(&other_pin, MEMBER), Verdict::Unknown);
    let unsupported = registry();
    let bad = require(&unsupported, pin, &unsupported.data);
    assert_eq!(decision(&bad, MEMBER), Verdict::Invalid);
}

#[test]
#[ignore = "live Lean comparison"]
fn signed_replays_match_lean() {
    let oracle = std::process::Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean-cbcl"))
        .args(["env", "lean", "--run", "ThreadWitnessOracle.lean"])
        .output()
        .unwrap();
    assert!(
        oracle.status.success(),
        "{}",
        String::from_utf8_lossy(&oracle.stderr)
    );
    let key = SigningKey::from_bytes(&[7; 32]);
    let source = issue(SOURCE, &key, &actor(&key), "");
    let pin = module().semantics();
    let others = registry();
    let good = require(&source, pin, &source.data);
    let pending = require(&source, pin, &parse("()").unwrap());
    let rejected = require(&others, pin, &others.data);
    let mut count = 0;
    let wrong = multihash::encode(&[77; 32]);
    for line in String::from_utf8(oracle.stdout).unwrap().lines() {
        let input: Vec<_> = line.split_whitespace().collect();
        let [mode, signed, admitted, holds, expected] = input.as_slice() else {
            panic!("{line}")
        };
        let r = match *admitted {
            "V" => &good,
            "U" => &pending,
            "I" => &rejected,
            _ => panic!("{line}"),
        };
        let mut data = r.data.clone();
        if *signed == "false" {
            let SExpr::List(xs) = &mut data else {
                unreachable!()
            };
            let SExpr::List(row) = &mut xs[2] else {
                unreachable!()
            };
            row[1] = SExpr::Atom(cbcl_core::sexpr::Atom::Str("A".repeat(86)));
        }
        let selector = match *mode {
            "0" => format!(r#""{}""#, r.root),
            "4" => format!(
                ":registry (signed-by {})",
                actor(&SigningKey::from_bytes(&[8; 32]))
            ),
            _ => selected(r),
        };
        let mut policy = treasury(r, &selector, MEMBER);
        if *mode == "3" {
            policy = policy.replace(&r.dialect, &wrong)
        }
        let d = install(&policy);
        let signer = if *holds == "true" { "@alice" } else { "@bob" };
        let address = if *mode == "2" { &wrong } else { &r.root };
        let result = match mint(&d, signer, address, &data) {
            Admission::Accepted => "V",
            Admission::Pending => "U",
            Admission::Rejected(_) => "I",
        };
        assert_eq!(result, *expected, "{line}");
        count += 1;
    }
    assert_eq!(count, 60);
}

// Re-sign altered acts so the rejection must come from the protocol.
#[test]
fn only_admitted_source_acts_contribute() {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
    use cbcl_core::sexpr::Atom;
    let mut r = registry();
    let SExpr::List(rows) = r.data.clone() else {
        unreachable!()
    };
    let registrar = SigningKey::from_bytes(&[7; 32]);
    let other = SigningKey::from_bytes(&[8; 32]);
    let wrong = multihash::encode(&[41; 32]);
    let role = actor(&other);
    let source = |signer: &str, verb: &str, thread: &str, cause: &str, key: &SigningKey| {
        let m = msg(&format!(
            r#"(signed {signer} (lang accreditation
         ({verb} @auditor :who @alice :thread "{thread}" :caused-by {cause})))"#
        ));
        let row = SExpr::List(vec![
            SExpr::from(&m),
            SExpr::Atom(Atom::Str(URL_SAFE_NO_PAD.encode(sign(&m, key)))),
        ]);
        SExpr::List(vec![rows[0].clone(), rows[1].clone(), rows[2].clone(), row])
    };
    let fixed = install(&treasury(&r, &selected(&r), MEMBER));
    for (verb, thread, cause, target, key, result) in [
        (
            "accredit",
            "season",
            &r.root,
            &role,
            &other,
            Verdict::Invalid,
        ),
        (
            "accredit",
            "other",
            &r.root,
            &r.authority,
            &registrar,
            Verdict::Invalid,
        ),
        (
            "accredit",
            "season",
            &wrong,
            &r.authority,
            &registrar,
            Verdict::Unknown,
        ),
        (
            "accredit",
            "season",
            &r.root,
            &r.authority,
            &registrar,
            Verdict::Valid,
        ),
    ] {
        r.data = source(target, verb, thread, cause, key);
        assert_eq!(replay(&fixed, "@alice", &r), result)
    }
    r.data = source(&r.authority, "tell", "season", &r.root, &registrar);
    assert_eq!(
        decision(&r, "(exists (tell :who ?signer))"),
        Verdict::Invalid
    );
}

#[test]
fn replay_does_not_depend_on_delivery_order() {
    let mut r = registry();
    let SExpr::List(rows) = &mut r.data else {
        unreachable!()
    };
    let key = SigningKey::from_bytes(&[7; 32]);
    let other = msg(&format!(
        r#"(signed {} (lang accreditation
      (accredit @auditor :who @bob :thread "season" :caused-by {})))"#,
        r.authority, r.root
    ));
    let SExpr::List(mut extra) =
        transcript(parse(SOURCE).unwrap(), [(&other, &sign(&other, &key))])
    else {
        unreachable!()
    };
    rows.push(extra.pop().unwrap());
    assert_eq!(decision(&r, "(= (value issued) 2)"), Verdict::Valid);
    let SExpr::List(rows) = &mut r.data else {
        unreachable!()
    };
    rows.swap(3, 4);
    assert_eq!(decision(&r, "(= (value issued) 2)"), Verdict::Valid);
}

#[test]
fn authorisation_is_bound_to_the_exact_proposal() {
    use cbcl_core::{
        store::ContentHash,
        witness::{statement, Scope},
    };
    let key = SigningKey::from_bytes(&[7; 32]);
    let source = SOURCE.replace(
        "(require :who agent-key)",
        "(require :who agent-key) (require :proposal string)",
    );
    // The nomination and the dialect are fixed before requesting approval.
    let before = issue(&source, &key, "@alice", r#":proposal "pending""#);
    let d = install(&treasury(
        &before,
        &selected(&before),
        "(exists (accredit :proposal ?statement))",
    ));
    let proposal = msg(&format!(
        r#"(signed @alice (lang treasury (mint @room :amount 10
        :registry "{}" :thread "coins" :caused-by begin)))"#,
        before.root
    ));
    let challenge = statement(&d, &proposal, &ContentHash("begin".into()), Scope::Act).unwrap();
    let approval = issue(
        &source,
        &key,
        "@alice",
        &format!(r#":proposal "{challenge}""#),
    );
    assert_eq!(before.root, approval.root);
    assert_eq!(replay(&d, "@alice", &approval), Verdict::Valid);
    assert_eq!(replay(&d, "@bob", &approval), Verdict::Invalid);
    let changed = msg(&format!(
        r#"(signed @alice (lang treasury (mint @room :amount 11
        :registry "{}" :thread "coins" :caused-by begin :witness {})))"#,
        approval.root, approval.data
    ));
    let act = Act::from_message(changed, "@alice").unwrap();
    assert!(matches!(
        admit_with_verifier(&d, &ThreadId("coins".into()), &[], &act, &Trace),
        Admission::Rejected(_)
    ));
}
