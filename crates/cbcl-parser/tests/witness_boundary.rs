//! Exercise protocol dispatch on real signed-envelope shapes. The fixture
//! gate stands in for transport authentication, just as in witness.rs.
use cbcl_core::{
    admission::{AdmissionGate, AdmissionMonitor as Core, AdmissionState},
    dialect::Dialect,
    message::Message,
    protocol::{CausalViolation, VerificationResult},
    role::Endpoint,
    state::{wire_address, Act},
    store::{ContentHash, ThreadId},
    threads::parse_root,
    witness::{self, Request, Scope, Unavailable, Verdict, Verifier},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{self, Admission},
};
use cbcl_witness::{AdmissionMonitor, Evidence, NoProfiles, Policy};

struct Auth;
impl AdmissionGate for Auth {
    fn authenticate(&self, m: &Message) -> Result<ContentHash, String> {
        Ok(ContentHash(wire_address(m)))
    }
}

fn endpoint() -> Endpoint {
    Endpoint {
        role: "author".into(),
        occupant: None,
    }
}

fn install(src: &str) -> Dialect {
    parse_and_install_dialect(&parse(src).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn message(src: &str) -> Message {
    parse_message(&parse(src).unwrap()).unwrap()
}

fn fixture(clauses: &str, outer: &str, inner: &str) -> (Dialect, Message) {
    fixture_with_payload(clauses, outer, "", inner)
}

fn fixture_with_payload(
    clauses: &str,
    outer: &str,
    payload: &str,
    inner: &str,
) -> (Dialect, Message) {
    let d = install(&format!(
        "(define records (cbcl) @owner
        (roles (author reader))
        (extend publish (to) :from author :to reader (tell to))
        (protocol (then begin publish)) {clauses})"
    ));
    let pin = d.hash.as_ref().unwrap();
    let m = message(&format!(
        r#"(with-roles ((author @alice) (reader @bob))
        :dialect "{pin}" {outer} (signed @alice "fixture"
        (lang records (publish @bob {payload} :thread t :caused-by begin {inner}))))"#
    ));
    (d, m)
}

const RULE: &str = "(witness publish (= (context act signer) @alice))";
const DATA: &str = ":witness ()";

struct Probe(Verdict);
impl Verifier for Probe {
    fn verify(&self, r: &Request<'_>) -> Verdict {
        assert_eq!(r.signer, "@alice");
        assert_eq!(
            r.statement(Scope::Act),
            witness::statement(r.dialect, r.message, r.root, Scope::Act)
        );
        assert!(r.act_evidence.is_some());
        self.0
    }
}

fn gate((d, m): &(Dialect, Message), verifier: &dyn Verifier) -> Verdict {
    let cast = parse_root(d, m).unwrap();
    witness::verify(d, m, &cast, &ContentHash(wire_address(m)), verifier)
}

#[test]
fn bare_monitor_never_skips_a_guarded_nomination() {
    let (d, m) = fixture(RULE, "", DATA);
    let mut bare = Core::new(d.clone(), endpoint(), m.clone(), Auth).unwrap();
    assert_eq!(bare.step().unwrap().state, AdmissionState::Pending);
    assert_eq!(bare.pending_len(), 1);
    let mut policy = AdmissionMonitor::new(d, endpoint(), m, Auth).unwrap();
    assert_eq!(policy.step().unwrap().state, AdmissionState::Accepted);

    let (d, m) = fixture("", "", "");
    let mut plain = Core::with_verifier(d, endpoint(), m, Auth, Probe(Verdict::Invalid)).unwrap();
    assert_eq!(plain.step().unwrap().state, AdmissionState::Accepted);
}

#[test]
fn envelope_errors_precede_even_a_permissive_interpreter() {
    for (outer, inner) in [("", ""), (DATA, DATA)] {
        let input = fixture(RULE, outer, inner);
        assert_eq!(gate(&input, &Probe(Verdict::Valid)), Verdict::Invalid);
        assert_eq!(gate(&input, &Unavailable), Verdict::Invalid);
    }
    let duplicate = parse("(publish @bob :witness () :witness ())").unwrap();
    assert!(parse_message(&duplicate).is_err());
    let only_root = fixture("(witness cast (= 1 1))", DATA, "");
    assert_eq!(gate(&only_root, &Unavailable), Verdict::Unknown);
}

#[test]
fn prepared_request_distinguishes_witness_keys_from_keyword_values() {
    let rules = format!("(witness cast (= 1 1)) {RULE}");
    // The first :witness is the value of :label. Only the second is a key.
    let (dialect, msg) = fixture(&rules, DATA, ":label :witness :witness ((@alice :n 1))");
    let (_, proposal) = fixture(&rules, "", ":label :witness");
    let cast = parse_root(&dialect, &msg).unwrap();
    let root = ContentHash(wire_address(&msg));
    let request = Request::prepare(&dialect, &msg, &cast, &root)
        .unwrap()
        .unwrap();

    assert_eq!(
        request.obligations(),
        &witness::obligations(&dialect).unwrap()
    );
    assert_eq!(request.simple, *proposal.innermost_simple().unwrap());
    assert_eq!(request.cast_evidence, Some(&parse("()").unwrap()));
    assert_eq!(
        request.act_evidence,
        Some(&parse("((@alice :n 1))").unwrap())
    );
    for scope in [Scope::Cast, Scope::Act] {
        assert_eq!(
            request.statement(scope).unwrap(),
            witness::statement(&dialect, &proposal, &root, scope).unwrap()
        );
    }
}

#[test]
fn role_free_admission_uses_the_same_boundary() {
    let d = install(&format!(
        "(define records (cbcl) @owner
        (extend publish (to) (tell to)) (protocol (then begin publish)) {RULE})"
    ));
    let m = message(
        "(signed @alice (lang records (publish @bob :thread t :caused-by begin :witness ())))",
    );
    let act = Act::from_message(m, "@alice").unwrap();
    let t = ThreadId("t".into());
    let admit = |v: &dyn Verifier| state_exports::admit_with_verifier(&d, &t, &[], &act, v);
    assert_eq!(admit(&Unavailable), Admission::Pending);
    assert_eq!(admit(&Probe(Verdict::Valid)), Admission::Accepted);
    assert!(matches!(
        admit(&Probe(Verdict::Invalid)),
        Admission::Rejected(_)
    ));
    #[cfg(not(feature = "witness"))]
    assert_eq!(state_exports::admit(&d, &t, &[], &act), Admission::Pending);
    #[cfg(feature = "witness")]
    assert_eq!(state_exports::admit(&d, &t, &[], &act), Admission::Accepted);
}

fn render(result: VerificationResult) -> &'static str {
    match result {
        VerificationResult::Valid => "valid",
        VerificationResult::Unknown => "unknown",
        VerificationResult::Violation(_) => "invalid",
    }
}

#[test]
#[ignore = "runs the executable Lean gate in proof CI"]
fn split_dispatch_matches_lean_and_the_combined_evaluator() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessBoundaryOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut lean = stdout.lines();
    let plain = fixture("", "", "");
    let malformed = fixture(RULE, "", "");
    let guarded = fixture(RULE, "", DATA);
    let rules = ["(= 1 1)", "(= 1 2)", "(member sender pending)"];
    let snapshot = witness::address(&parse("fact").unwrap());
    let policy = Policy {
        profiles: NoProfiles,
        evidence: Evidence::default(),
    };
    for ordinary in [
        VerificationResult::Valid,
        VerificationResult::Violation(CausalViolation::MissingCausedBy),
        VerificationResult::Unknown,
    ] {
        let check = |v: Verdict| render(ordinary.clone().meet(v.admission()));
        for input in [&plain, &malformed, &guarded] {
            assert_eq!(check(gate(input, &Unavailable)), lean.next().unwrap());
        }
        for v in [Verdict::Valid, Verdict::Invalid, Verdict::Unknown] {
            assert_eq!(check(gate(&guarded, &Probe(v))), lean.next().unwrap());
        }
        for cast in rules {
            for act in rules {
                let input = fixture(
                    &format!(
                        r#"(set pending (snapshot "{snapshot}"))
                    (witness cast {cast}) (witness publish {act})"#
                    ),
                    DATA,
                    DATA,
                );
                let value = gate(&input, &policy);
                let split = check(value);
                let (before, after) = lean.next().unwrap().split_once('|').unwrap();
                assert_eq!((split, split), (before, after), "{cast} {act}");
                let mut monitor =
                    AdmissionMonitor::new(input.0, endpoint(), input.1, Auth).unwrap();
                assert_eq!(
                    monitor.explain_witness(monitor.root()).unwrap().verdict,
                    value
                );
                let observed = match monitor.step().unwrap().state {
                    AdmissionState::Accepted => Verdict::Valid,
                    AdmissionState::Pending => Verdict::Unknown,
                    AdmissionState::Rejected(_) => Verdict::Invalid,
                };
                assert_eq!(observed, value);
            }
        }
    }
    assert_eq!(lean.next(), None);
}

#[test]
#[ignore = "compares source binding with Lean in proof CI"]
fn source_selectors_match_lean_and_signed_replay() {
    use cbcl_core::canonical::dialect_canonical_bytes;
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessSurfaceOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let cases = String::from_utf8(output.stdout).unwrap();
    let pending = witness::address(&parse("later").unwrap());
    let policy = Policy {
        evidence: Evidence::default(),
        profiles: NoProfiles,
    };
    let fields = r#":amount 9 :claimed-signer @mallory :kind :draft :input (9) :witness ()"#;
    let mut seen = std::collections::BTreeSet::new();
    for case in cases.lines() {
        let mut items = case.split('\t');
        let source = items.next().unwrap();
        let signed = items.next().unwrap();
        let expected = items.next().unwrap();
        assert!(items.next().is_none());
        let make = |target: &str, rule: &str| {
            fixture_with_payload(
                &format!(r#"(set pending (snapshot "{pending}")) (witness {target} {rule})"#),
                "",
                r#""paper""#,
                fields,
            )
        };
        let new = make("publish", source);
        let old = make("(act publish)", signed);
        assert_eq!(new.0.witnesses, old.0.witnesses, "{case}");
        assert_eq!(
            dialect_canonical_bytes(&new.0),
            dialect_canonical_bytes(&old.0),
            "{case}"
        );
        for input in [&new, &old] {
            assert_eq!(render(gate(input, &policy).admission()), expected, "{case}");
        }
        seen.insert(expected);
    }
    assert_eq!(cases.lines().count(), 243);
    assert_eq!(seen.len(), 3);
}

#[test]
fn signer_binding_comes_from_the_envelope_even_with_a_sender_claim() {
    // The fixture supplies an authenticated @alice. A transport may also
    // require the routing field to agree before submitting the act.
    let input = fixture(RULE, "", ":sender @mallory :witness ()");
    assert_eq!(
        input.1.innermost_simple().unwrap().sender(),
        Some("@mallory")
    );
    assert_eq!(
        gate(
            &input,
            &Policy {
                profiles: NoProfiles,
                evidence: Evidence::default()
            }
        ),
        Verdict::Valid
    );
    assert_eq!(gate(&input, &Probe(Verdict::Valid)), Verdict::Valid);
}

#[test]
fn signer_is_reserved_only_as_a_parameter_name() {
    let forged = parse("(tell :signer @mallory)").unwrap();
    assert!(parse_message(&forged).is_err());
    assert!(Message::parse_lax(&forged).is_err());
    let mut m = message("(tell :sender @alice :label :signer :nested (:signer @mallory))");
    assert_eq!(m.sender(), Some("@alice"));
    let mut act = Act::from_message(m.clone(), "@alice").unwrap();
    assert_eq!(act.fields["label"], parse(":signer").unwrap());
    let Message::Simple { params, .. } = &mut m else {
        unreachable!()
    };
    params.extend([parse(":signer").unwrap(), parse("@mallory").unwrap()]);
    assert!(!cbcl_core::state::keyword_fields(&m).contains_key("signer"));
    assert!(Act::from_message(m.clone(), "@alice").is_err());
    act.message = m;
    assert!(act.validate_identity().is_err());

    for rule in ["require", "optional"] {
        let shape = |key| {
            format!(
                "(define records (cbcl) @owner
            (extend publish (to) (tell to))
            (shape publish ({rule} :{key} string)))"
            )
        };
        install(&shape("claimed-signer"));
        let err = cbcl_parser::parse_dialect(&parse(&shape("signer")).unwrap()).unwrap_err();
        assert!(err.contains(":signer"), "{err}");
    }
}
