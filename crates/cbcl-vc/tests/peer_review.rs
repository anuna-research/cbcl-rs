mod common;
use cbcl_core::{
    admission::{AdmissionGate, AdmissionState},
    canonical::{canonical_encode, dialect_hash},
    message::Message,
    role::Endpoint,
    sexpr::SExpr,
    state::wire_address,
    store::ContentHash,
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_vc::Researcher;
use cbcl_witness::AdmissionMonitor;
use cbcl_witness::{statement, Scope};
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

fn replay(case: Case) -> AdmissionState {
    let authority = did(&SigningKey::from_bytes(&[11; 32]));
    assert!(SOURCE.contains(&authority), "{authority}");
    let d = parse_and_install_dialect(&parse(SOURCE).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone();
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
    for (id, name, org) in [
        (1, "@alice", "Sydney"),
        (2, "@bob", "Melbourne"),
        (3, "@carol", "ANU"),
    ] {
        let holder = SigningKey::from_bytes(&[id; 32]);
        let (_, vp) = present(
            name,
            org,
            &holder,
            &challenge,
            if id == 2 { case } else { Case::Good },
        );
        rows.push_str(&format!(
            r#"({name} :organisation "{org}" :researcher (inline "{vp}"))"#
        ));
    }
    let msg = root(&format!(":witness ({rows})"));
    let alice = SigningKey::from_bytes(&[1; 32]);
    let gate = Gate(
        alice.verifying_key(),
        alice.sign(&canonical_encode(&SExpr::from(&msg))),
    );
    if case == Case::Good {
        use cbcl_parser::state_exports::{admit, admit_with_evidence, Admission};
        gate.authenticate(&msg).unwrap();
        let act = cbcl_core::state::Act::from_message(msg.clone(), "@alice").unwrap();
        let thread = cbcl_core::store::ThreadId("review-42".into());
        assert_eq!(admit(&d, &thread, &[], &act), Admission::Pending);
        assert_eq!(
            admit_with_evidence(&d, &thread, &[], &act, &Default::default(), &Researcher),
            Admission::Accepted
        );
    }
    let mut monitor = AdmissionMonitor::with_profiles(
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
    if case == Case::WrongIssuer {
        let report = monitor.explain_witness(monitor.root()).unwrap();
        let text = report.to_string();
        assert!(
            text.contains("@bob")
                && text.contains("researcher")
                && text.contains("issuer is outside"),
            "{text}"
        );
        assert!(!text.contains("eyJ") && !text.contains("Melbourne"));
        assert_eq!(report.missing().count(), 0);
    }
    monitor.step().unwrap().state
}

#[test]
fn independent_holders_one_authority_three_institutions() {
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
