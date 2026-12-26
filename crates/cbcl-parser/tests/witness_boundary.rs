//! Exercise protocol dispatch on real signed-envelope shapes. The fixture
//! gate stands in for transport authentication, just as in witness.rs.
use cbcl_core::{
    admission::{AdmissionGate, AdmissionMonitor as Core, AdmissionState},
    dialect::Dialect,
    message::Message,
    role::Endpoint,
    state::{wire_address, Act},
    store::{ContentHash, ThreadId},
    witness::{self, Request, Scope, Unavailable, Verdict, Verifier},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{self, Admission},
};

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

const RULE: &str = r#"(witness publish (lang test :pin "f12200000000000000000000000000000000000000000000000000000000000000000" opaque))"#;
const DATA: &str = ":witness ()";

struct Probe(Verdict);
impl Verifier for Probe {
    fn verify(&self, r: &Request<'_>) -> Verdict {
        assert_eq!(r.signer, "@alice");
        assert!(r.obligation.policy[0].is_symbol("opaque"));
        assert_eq!(r.obligation.language, "test");
        assert_eq!(r.cast.singleton["reader"].0, "@bob");
        assert!(!cbcl_core::state::keyword_fields(r.simple).contains_key("witness"));
        self.0
    }
}
fn gate((d, m): &(Dialect, Message), verifier: &dyn Verifier) -> Verdict {
    let cast = cbcl_core::intend::cast_of(m, d).unwrap();
    witness::verify(d, m, &cast, &ContentHash(wire_address(m)), verifier)
}

#[test]
fn bare_monitor_never_skips_a_guarded_nomination() {
    let (d, m) = fixture(RULE, "", DATA);
    let mut bare = Core::new(d.clone(), endpoint(), m.clone(), Auth).unwrap();
    assert_eq!(bare.step().unwrap().state, AdmissionState::Pending);
    assert_eq!(bare.pending_len(), 1);
    let mut policy = Core::with_verifier(d, endpoint(), m, Auth, Probe(Verdict::Valid)).unwrap();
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
    let only_root = fixture(&RULE.replace("publish", "cast"), DATA, "");
    assert_eq!(gate(&only_root, &Unavailable), Verdict::Unknown);
}

#[test]
fn signer_is_authenticated_and_keyword_values_are_data() {
    let (d, msg) = fixture(RULE, "", ":sender @mallory :label :witness :witness ()");
    let root = ContentHash(wire_address(&msg));
    let (_, clean) = fixture(RULE, "", ":sender @mallory :label :witness");
    assert_eq!(
        witness::statement(&d, &msg, &root, Scope::Act),
        witness::statement(&d, &clean, &root, Scope::Act)
    );
    assert_eq!(
        gate(&(d.clone(), msg.clone()), &Probe(Verdict::Valid)),
        Verdict::Valid
    );
    let act = Act::from_message(msg, "@mallory").unwrap();
    assert!(matches!(
        state_exports::admit_with_verifier(
            &d,
            &ThreadId("t".into()),
            &[],
            &act,
            &Probe(Verdict::Valid)
        ),
        Admission::Rejected(_)
    ));
    assert!(parse_message(&parse("(tell :signer @alice)").unwrap()).is_err());
}

struct Pair(Verdict, Verdict);
impl Verifier for Pair {
    fn verify(&self, r: &Request<'_>) -> Verdict {
        match r.scope {
            Scope::Cast => {
                assert!(r.evidence.is_symbol("outer"));
                self.0
            }
            Scope::Act => {
                assert!(r.evidence.is_symbol("inner"));
                self.1
            }
        }
    }
}

fn matrix() -> String {
    let mut result = String::new();
    let entries = [
        "invalid",
        "unknown",
        "valid",
        "plain",
        "missing",
        "unavailable",
    ];
    let label = |v| match v {
        Verdict::Valid => "valid",
        Verdict::Unknown => "unknown",
        Verdict::Invalid => "invalid",
    };
    let outcome = |mode| match mode {
        "invalid" | "missing" => Verdict::Invalid,
        "unknown" | "unavailable" => Verdict::Unknown,
        "valid" | "plain" => Verdict::Valid,
        _ => unreachable!(),
    };
    let attached = |mode| !matches!(mode, "plain" | "missing");
    for base in [Verdict::Invalid, Verdict::Unknown, Verdict::Valid] {
        for outer in entries {
            for inner in entries {
                let pair = Pair(outcome(outer), outcome(inner));
                let mut rules = String::new();
                if outer != "plain" {
                    rules.push_str(&RULE.replace("publish", "cast"))
                }
                if inner != "plain" {
                    rules.push_str(RULE)
                }
                let input = fixture(
                    &rules,
                    if attached(outer) {
                        ":witness outer"
                    } else {
                        ""
                    },
                    if attached(inner) {
                        ":witness inner"
                    } else {
                        ""
                    },
                );
                let actual = gate(&input, &pair);
                assert_eq!(
                    actual,
                    outcome(outer).min(outcome(inner)),
                    "{outer} {inner}"
                );
                let admission = base.admission().meet(actual.admission());
                let final_result = base.min(actual);
                assert_eq!(admission, final_result.admission());
                result += &format!("{} {outer} {inner} {}\n", label(base), label(final_result));
            }
        }
    }
    result
}

#[test]
fn every_applicable_target_must_pass() {
    assert_eq!(matrix().lines().count(), 108);
}

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn dispatch_matches_lean() {
    let run = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessBoundaryOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stdout)
    );
    assert_eq!(String::from_utf8(run.stdout).unwrap(), matrix());
}

#[path = "witness_composition/mod.rs"]
mod composition;
