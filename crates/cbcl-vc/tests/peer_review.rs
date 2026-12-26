mod common;
use cbcl_core::admission::AdmissionMonitor;
use cbcl_core::witness::{statement, Scope};
use cbcl_core::{
    admission::{AdmissionGate, AdmissionState},
    canonical::{canonical_encode, dialect_hash},
    dialect::Dialect,
    message::Message,
    role::Endpoint,
    sexpr::SExpr,
    state::wire_address,
    store::ContentHash,
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_vc::{Researcher, PROFILE};
use cbcl_witness_wasm::InspectionError;
use common::{did, present, Case};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

const SOURCE: &str = include_str!("../examples/peer-review.cbcl");

// This fixture has one detached transport signature for @alice. The gate
// checks it over the whole envelope, including the cast and all presentations.
struct Gate(VerifyingKey, Signature);
impl AdmissionGate for Gate {
    fn authenticate(&self, msg: &Message) -> Result<ContentHash, String> {
        self.0
            .verify_strict(&canonical_encode(&SExpr::from(msg)), &self.1)
            .map_err(|e| e.to_string())?;
        Ok(ContentHash(wire_address(msg)))
    }
}

const PEOPLE: [(u8, &str, &str); 3] = [
    (1, "@alice", "Sydney"),
    (2, "@bob", "Melbourne"),
    (3, "@carol", "ANU"),
];

fn install(source: &str) -> Dialect {
    parse_and_install_dialect(&parse(source).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn replay(case: Case) -> AdmissionState {
    evaluate(install(SOURCE), case, &PEOPLE)
}

// Sign each presentation against this exact dialect and nomination, including
// tests that change only the policy. A stale challenge would mask a policy bug.
fn evaluate(d: Dialect, case: Case, people: &[(u8, &str, &str)]) -> AdmissionState {
    let root = |attachment: &str| {
        parse_message(
            &parse(&format!(
                r#"
        (with-roles ((author @alice) (reviewer @bob @carol))
          :dialect "{}" {attachment}
          (signed @alice (hello :thread "review-42" :caused-by begin)))"#,
                dialect_hash(&d)
            ))
            .unwrap(),
        )
        .unwrap()
    };
    let challenge = statement(&d, &root(""), &ContentHash(String::new()), Scope::Cast).unwrap();
    let mut rows = String::new();
    for &(id, name, org) in people {
        let holder = SigningKey::from_bytes(&[id; 32]);
        let (_, vp) = present(
            name,
            org,
            &holder,
            &challenge,
            if id == 2 { case } else { Case::Good },
        );
        rows.push_str(&format!(r#"({name} "{org}" "{vp}")"#));
    }
    let msg = root(&format!(":witness ({rows})"));
    let alice = SigningKey::from_bytes(&[1; 32]);
    let gate = Gate(
        alice.verifying_key(),
        alice.sign(&canonical_encode(&SExpr::from(&msg))),
    );
    use cbcl_parser::state_exports::{admit, admit_with_verifier, Admission};
    gate.authenticate(&msg).unwrap();
    let act = cbcl_core::state::Act::from_message(msg.clone(), "@alice").unwrap();
    let thread = cbcl_core::store::ThreadId("review-42".into());
    assert_eq!(admit(&d, &thread, &[], &act), Admission::Pending);
    let direct = admit_with_verifier(&d, &thread, &[], &act, &Researcher);
    let mut monitor = AdmissionMonitor::with_verifier(
        d,
        Endpoint {
            role: "author".into(),
            occupant: None,
        },
        msg,
        gate,
        Researcher,
    )
    .unwrap();
    let monitored = monitor.step().unwrap().state;
    assert!(
        matches!(
            (&direct, &monitored),
            (Admission::Accepted, AdmissionState::Accepted)
                | (Admission::Rejected(_), AdmissionState::Rejected(_))
                | (Admission::Pending, AdmissionState::Pending)
        ),
        "{direct:?} vs {monitored:?}"
    );
    monitored
}

#[test]
fn independent_holders_one_authority_three_institutions() {
    let authority = did(&SigningKey::from_bytes(&[11; 32]));
    assert!(SOURCE.contains(&authority), "{authority}");
    assert_eq!(replay(Case::Good), AdmissionState::Accepted);
}

#[test]
fn mismatched_or_unsupported_presentations_never_pass() {
    for case in [
        Case::WrongIssuer,
        Case::WrongHolder,
        Case::BadSignature,
        Case::WrongStatement,
        Case::WrongKey,
        Case::WrongOrg,
        Case::Expired,
        Case::Revocable,
        Case::Unaccredited,
    ] {
        assert!(matches!(replay(case), AdmissionState::Rejected(_)));
    }
}

#[test]
fn inspect_the_pinned_cast_without_a_nomination() {
    let d = install(SOURCE);
    let m = Researcher::module(PROFILE).unwrap();
    assert!(SOURCE.contains(m.semantics()));
    let inspect = |call: &str| {
        let expr = parse(&format!("(lang {PROFILE} {call})")).unwrap();
        m.inspect(&d, None, &expr)
    };
    let SExpr::List(items) = inspect("(describe)").unwrap() else {
        panic!("expected catalogue")
    };
    for topic in [
        "describe",
        "context",
        "check",
        "verify",
        "issuer",
        "at",
        "universities",
        "witness",
        "challenge",
    ] {
        let SExpr::List(reply) = inspect(&format!("(describe {topic})")).unwrap() else {
            panic!("missing topic")
        };
        assert_eq!(reply.len(), 5);
        assert!(items[4..].contains(&reply[4]), "{topic}");
    }
    assert_eq!(inspect("(check)").unwrap().to_string(), "(ok)");
    assert!(inspect("(describe context)")
        .unwrap()
        .to_string()
        .contains("sealed cast"));
    for bad in ["(describe missing)", "(check :signer @bob)", "(verify)"] {
        assert!(matches!(inspect(bad), Err(InspectionError::Diagnostic(_))));
    }
    let wrong = install(&SOURCE.replace("(witness cast", "(witness review"));
    assert!(
        matches!(m.check(&wrong, Some("review")),Err(InspectionError::Diagnostic(msg)) if msg.contains("cast-scoped"))
    );
    let unpinned = install(&SOURCE.replace(m.semantics(), &format!("f1220{}", "0".repeat(64))));
    assert_eq!(m.check(&unpinned, None), Err(InspectionError::PinMismatch));
    assert_eq!(
        m.describe(&unpinned, None, None),
        Err(InspectionError::PinMismatch)
    );
}

fn with_body(body: &str) -> Dialect {
    let (head, _) = SOURCE.split_once("(verify").unwrap();
    install(&format!("{head}{body})))"))
}

#[test]
fn the_function_and_all_three_arguments_are_required() {
    let rule = cbcl_core::witness::obligations(&install(SOURCE)).unwrap()[&None]
        .leaves()
        .next()
        .unwrap()
        .policy[0]
        .to_string();
    let flat = rule
        .strip_prefix("(verify ")
        .unwrap()
        .strip_suffix(')')
        .unwrap();
    let issuer = did(&SigningKey::from_bytes(&[11; 32]));
    let m = Researcher::module(PROFILE).unwrap();
    for body in [
        flat.to_string(),
        format!("{rule} (check)"),
        "(describe)".into(),
        "(check)".into(),
        "(verify)".into(),
        rule.replace(&format!(r#"(issuer "{issuer}")"#), ""),
        rule.replace(r#"(at "2026-07-01T00:00:00Z")"#, ""),
        rule.replace(r#"(universities "Sydney" "Melbourne" "ANU")"#, ""),
        rule.replace("(verify ", "(trust "),
        rule.replace(&issuer, "did:key:bad"),
        rule.replace("2026-07-01T00:00:00Z", "now"),
        rule.replace("\"ANU\"", "\"Sydney\""),
        rule.replace("\"ANU\"", "an-atom"),
    ] {
        let d = with_body(&body);
        assert!(
            matches!(m.check(&d, None), Err(InspectionError::Diagnostic(_))),
            "{body}"
        );
        assert!(
            matches!(
                evaluate(d, Case::Good, &PEOPLE),
                AdmissionState::Rejected(_)
            ),
            "{body}"
        );
    }
}

#[test]
#[ignore = "requires lake build LeanCbcl.CastCredential"]
fn signed_nominations_match_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "CastCredentialOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let rows = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{rows}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let module = Researcher::module(PROFILE).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    for row in rows.lines() {
        let mut people = PEOPLE.to_vec();
        let mut case = Case::Good;
        let mut d = install(SOURCE);
        let mut fields = row.split_whitespace();
        let scenario = fields.next().unwrap();
        assert!(seen.insert(scenario));
        match scenario {
            "valid" => (),
            "permuted" => people.reverse(),
            "duplicate-key" => people[2].1 = "@bob",
            "duplicate-org" => people[2].2 = "Melbourne",
            "outsider" => people[2].1 = "@dave",
            "unlisted" => people[2].2 = "UWA",
            "missing" => people.truncate(2),
            "extra" => people.push(PEOPLE[0]),
            "challenge" => case = Case::WrongStatement,
            "too-few" => d = install(&SOURCE.replace(r#" "ANU""#, "")),
            "duplicate-list" => d = install(&SOURCE.replace("ANU", "Melbourne")),
            "flat" => {
                let rule = cbcl_core::witness::obligations(&d).unwrap()[&None]
                    .leaves()
                    .next()
                    .unwrap()
                    .policy[0]
                    .to_string();
                d = with_body(
                    rule.strip_prefix("(verify ")
                        .unwrap()
                        .strip_suffix(')')
                        .unwrap(),
                );
            }
            _ => panic!("{row}"),
        }
        let checked = module.check(&d, None).is_ok();
        let accepted = evaluate(d, case, &people) == AdmissionState::Accepted;
        assert_eq!(row, format!("{scenario} {checked} {accepted}"));
    }
    assert_eq!(seen.len(), 12);
}
