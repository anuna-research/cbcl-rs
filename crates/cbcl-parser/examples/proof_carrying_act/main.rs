//! Run with cargo run -p cbcl-parser --example proof_carrying_act.
//! The fixed signing key and trusted worker mapping are for this example only.
#[cfg(test)]
mod oracle;
mod profile;

use cbcl_core::{
    canonical::canonical_encode,
    dialect::Dialect,
    message::Message,
    sexpr::SExpr,
    state::Act,
    store::{ContentHash, ThreadId},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_evidence, Admission},
};
use cbcl_witness::{self as witness, Evidence, Scope};
use ed25519_dalek::{Signer, SigningKey};
use profile::Routes;

const ACT: &str = r#"(signed @worker
    (lang routes (publish-result @dispatch
      :program shortest-path :input (3 (0 1 4) (1 2 5) (0 2 12))
      :output 9 :thread "route-42" :caused-by begin)))"#;

fn dialect() -> Dialect {
    let source = parse(include_str!("shortest-path.cbcl")).unwrap();
    parse_and_install_dialect(&source)
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn message(text: &str) -> Message {
    parse_message(&parse(text).unwrap()).unwrap()
}

fn receipt(d: &Dialect, act: &str) -> SExpr {
    // A role-free opener binds begin, so no completed root exists yet.
    let challenge =
        witness::statement(d, &message(act), &ContentHash(String::new()), Scope::Act).unwrap();
    parse(&format!(r#"(route "{challenge}" (0 1) (0 4 9))"#)).unwrap()
}

fn attach(act: &str, proof: &str) -> Message {
    message(&act.replace(
        ":thread",
        &format!(":witness ((@worker :computation {proof})) :thread"),
    ))
}

fn replay(d: &Dialect, msg: Message, objects: &Evidence) -> Admission {
    let key = SigningKey::from_bytes(&[17; 32]);
    let bytes = canonical_encode(&SExpr::from(&msg));
    let signature = key.sign(&bytes);

    // Receiver boundary. The pinned worker key authenticates all fields,
    // including the evidence commitment, before witness evaluation.
    key.verifying_key()
        .verify_strict(&bytes, &signature)
        .unwrap();
    let act = Act::from_message(msg, "@worker").unwrap();
    admit_with_evidence(d, &ThreadId("route-42".into()), &[], &act, objects, &Routes)
}

fn main() {
    let d = dialect();
    let proof = receipt(&d, ACT);
    let pin = witness::address(&proof);
    let msg = attach(ACT, &format!("(ref \"{pin}\")"));
    let mut objects = Evidence::default();
    let before = replay(&d, msg.clone(), &objects);
    assert_eq!(before, Admission::Pending);
    let report = witness::explain(
        &d,
        &msg,
        &Default::default(),
        &ContentHash(String::new()),
        &objects,
        &Routes,
    );
    println!("{report}");
    assert_eq!(
        report.missing().cloned().collect::<Vec<_>>(),
        [witness::Dependency::Evidence(pin.clone())]
    );
    objects.insert(&pin, proof).unwrap();
    let after = replay(&d, msg, &objects);
    assert_eq!(after, Admission::Accepted);
    println!("Before receipt delivery: {before:?}\nAfter receipt delivery: {after:?}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn referenced_proof_resolves_and_inline_proof_agrees() {
        main();
        let d = dialect();
        let msg = attach(ACT, &format!("(inline {})", receipt(&d, ACT)));
        assert_eq!(replay(&d, msg, &Evidence::default()), Admission::Accepted);
    }

    #[test]
    fn a_fresh_signature_and_challenge_do_not_make_a_false_result_true() {
        let d = dialect();
        for changed in [
            ACT.replace(":output 9", ":output 8"),
            ACT.replace("0 2 12", "0 2 6"),
            ACT.replace("0 1 4", "0 1 5"),
            ACT.replace("shortest-path", "other-program"),
            ACT.replace("0 2 12", "0 3 12"),
            ACT.replace("0 2 12", "0 2 -1"),
            ACT.replace("1 2 5", "1 2 9223372036854775807"),
        ] {
            let msg = attach(&changed, &format!("(inline {})", receipt(&d, &changed)));
            assert!(
                matches!(
                    replay(&d, msg, &Evidence::default()),
                    Admission::Rejected(_)
                ),
                "{changed}"
            );
        }
    }

    #[test]
    fn a_proof_cannot_be_transplanted_to_another_graph_with_the_same_optimum() {
        let d = dialect();
        let changed = ACT.replace("0 2 12", "0 2 11");
        let wrong = attach(&changed, &format!("(inline {})", receipt(&d, ACT)));
        assert!(matches!(
            replay(&d, wrong, &Evidence::default()),
            Admission::Rejected(_)
        ));
        let correct = attach(&changed, &format!("(inline {})", receipt(&d, &changed)));
        assert_eq!(
            replay(&d, correct, &Evidence::default()),
            Admission::Accepted
        );
    }
}
