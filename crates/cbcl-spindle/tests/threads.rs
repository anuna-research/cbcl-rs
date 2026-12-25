//! Replay source and consumer from their wire messages. The fixture gate
//! uses state addresses. In deployment it must also authenticate signatures.
use cbcl_core::{
    admission::{
        AdmissionGate,
        AdmissionState::{Accepted, Pending, Rejected},
    },
    canonical::dialect_hash,
    dialect::Dialect,
    message::Message,
    role::Endpoint,
    state::{Act, ScalarType, Value},
    store::ContentHash,
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_spindle::Spindle;
use cbcl_witness::AdmissionMonitor;
use cbcl_witness::{self as witness, LanguageModule, Phase, Profiles, StateSnapshot};
struct Gate;
impl AdmissionGate for Gate {
    fn authenticate(&self, m: &Message) -> Result<ContentHash, String> {
        Ok(ContentHash(
            Act::from_message(m.clone(), "fixture")?.address,
        ))
    }
}
fn msg(s: &str) -> Message {
    parse_message(&parse(s).unwrap()).unwrap()
}
fn install(src: &str) -> Dialect {
    parse_and_install_dialect(&parse(src).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}
fn endpoint(role: &str) -> Endpoint {
    Endpoint {
        role: role.into(),
        occupant: None,
    }
}
const SOURCE: &str = include_str!("../examples/accreditation.cbcl");
const CONSUMER: &str = include_str!("../examples/thread-treasury.cbcl");
fn registry(d: &Dialect, id: &str) -> AdmissionMonitor<Gate> {
    registry_with(d, id, "@alice")
}
fn registry_with(d: &Dialect, id: &str, who: &str) -> AdmissionMonitor<Gate> {
    let r = msg(&format!(
        r#"(with-roles ((registrar @bank) (reader @alice))
       :dialect "{}" :witness () (signed @bank (hello :thread "{id}" :caused-by begin)))"#,
        dialect_hash(d)
    ));
    let mut monitor = AdmissionMonitor::new(d.clone(), endpoint("registrar"), r, Gate).unwrap();
    assert!(monitor.thread_snapshot("issuers").is_err());
    assert_eq!(monitor.step().unwrap().state, Accepted);
    let issue = msg(&format!(
        r#"(signed @bank (lang accreditation
      (accredit @alice :who {who} :thread "{id}" :caused-by {})))"#,
        monitor.root().0
    ));
    monitor.receive(issue).unwrap();
    assert_eq!(monitor.step().unwrap().state, Accepted);
    monitor
}
fn treasury(
    d: &Dialect,
    source: &AdmissionMonitor<Gate>,
    policy: &str,
) -> AdmissionMonitor<Gate, Spindle> {
    treasury_with(d, source, policy, Spindle::new())
}
fn treasury_with<P: Profiles>(
    d: &Dialect,
    source: &AdmissionMonitor<Gate>,
    policy: &str,
    profiles: P,
) -> AdmissionMonitor<Gate, P> {
    let mut dialects = cbcl_core::dialect::DialectRegistry::new();
    dialects.install(d.clone()).unwrap();
    let draft =
        cbcl_parser::parse_dialect_with_registry(&parse(policy).unwrap(), &dialects).unwrap();
    dialects.install(draft).unwrap();
    let t = dialects.get(2).unwrap().clone();
    let root = msg(&format!(
        r#"(with-threads ((registry "{}"))
      (with-roles ((issuer @alice) (holder @bob)) :dialect "{}"
       (signed @alice (hello :thread "coin" :caused-by begin))))"#,
        source.root().0,
        dialect_hash(&t)
    ));
    let mut monitor =
        AdmissionMonitor::with_profiles(t, endpoint("issuer"), root, Gate, profiles).unwrap();
    monitor
        .provide_thread(source.thread_root().unwrap())
        .unwrap();
    assert_eq!(monitor.step().unwrap().state, Accepted);
    monitor
}
fn mint(root: &ContentHash, pin: &str) -> Message {
    msg(&format!(
        r#"(signed @alice (lang treasury (mint @bob :amount 100 :cut "{pin}"
      :thread "coin" :caused-by {} :witness ())))"#,
        root.0
    ))
}

#[test]
fn published_accreditation_pin_and_signing_bytes() {
    let bundle = format!("(dialects {SOURCE} {CONSUMER})");
    let registry = parse_and_install_dialect(&parse(&bundle).unwrap()).unwrap();
    let pin = "f1220718ee0733f5a1760578d9b89ea129cf9484c7ab3ea7f0afb1e6ba2ce792032f4";
    assert_eq!(dialect_hash(registry.get(1).unwrap()), pin);
    let bytes = cbcl_core::canonical::dialect_canonical_bytes(registry.get(2).unwrap());
    let segment = format!("(8:Sthreads(9:Sregistry70:S{pin}))");
    assert!(bytes
        .windows(segment.len())
        .any(|w| w == segment.as_bytes()));
    let published = cbcl_parser::define_text_str(&bundle).unwrap();
    assert_eq!(install(&published), *registry.get(2).unwrap());
}

#[test]
fn spindle_requires_the_bound_source_field_and_admission_provenance() {
    // Add an identically populated projection to isolate the field-name check.
    let d = install(&SOURCE.replace("(state", "(state (other (set-union accredit :who))"));
    let r = registry(&d, "season");
    let foreign = registry(&d, "elsewhere");
    let cut = r.thread_snapshot("issuers").unwrap();
    let mut t = treasury(&d, &r, CONSUMER);
    let deliver = |t: &mut AdmissionMonitor<Gate, Spindle>, s: StateSnapshot| {
        let pin = s.pin().to_string();
        t.provide_snapshot(&pin, s).unwrap();
        t.receive(mint(t.root(), &pin)).unwrap();
        t.step().unwrap().state
    };
    assert!(matches!(
        deliver(&mut t, foreign.thread_snapshot("issuers").unwrap()),
        Rejected(_)
    ));
    assert!(matches!(
        deliver(&mut t, r.thread_snapshot("other").unwrap()),
        Rejected(_)
    ));
    let pin = cut.pin().to_string();
    let id = t.receive(mint(t.root(), &pin)).unwrap();
    assert_eq!(t.step().unwrap().state, Pending);
    let report = t.explain_witness(&id).unwrap();
    assert_eq!(
        report.missing().cloned().collect::<Vec<_>>(),
        [witness::Dependency::Snapshot(pin.clone())]
    );
    assert!(
        report
            .to_string()
            .contains("from accredited → registry.issuers"),
        "{report}"
    );
    // Even identical bytes folded outside admission cannot assert provenance.
    let root = r.received_message(r.root()).unwrap().clone();
    let a = msg(&format!(
        r#"(signed @bank (lang accreditation
      (accredit @alice :who @alice :thread "season" :caused-by {})))"#,
        r.root().0
    ));
    let acts = [root, a].map(|m| Act::from_message(m, "@bank").unwrap());
    let raw = witness::state_snapshot(&d, "season", &acts, "issuers").unwrap();
    assert_eq!(raw.pin(), pin);
    t.provide_snapshot(&pin, raw).unwrap();
    assert_eq!(t.step().unwrap().state, Pending);
    t.provide_snapshot(&pin, cut).unwrap();
    assert_eq!(t.drain_ready().len(), 1);
    assert_eq!(t.state(&id), Some(&Accepted));

    // A late raw duplicate must not erase the established source.
    let raw = witness::state_snapshot(&d, "season", &acts, "issuers").unwrap();
    t.provide_snapshot(&pin, raw).unwrap();
    assert_eq!(
        t.explain_witness(&id).unwrap().verdict,
        witness::Verdict::Valid
    );
}

#[test]
fn missing_source_and_snapshot_are_reported_together_in_either_delivery_order() {
    use witness::{threads::BoundThreads, Dependency, Evidence, Verdict};

    let d = install(SOURCE);
    let r = registry(&d, "season");
    let t = treasury(&d, &r, CONSUMER);
    let pin = r.thread_snapshot("issuers").unwrap().pin().to_owned();
    let act = mint(t.root(), &pin);
    let spindle = Spindle::new();
    let root = Dependency::Thread(r.root().0.clone());
    let cut = Dependency::Snapshot(pin.clone());
    let check = |evidence: &Evidence, missing: &[Dependency]| {
        let report = witness::explain(t.dialect(), &act, t.cast(), t.root(), evidence, &spindle);
        assert_eq!(report.missing().cloned().collect::<Vec<_>>(), missing);
        let verdict = witness::verify(t.dialect(), &act, t.cast(), t.root(), evidence, &spindle);
        assert_eq!(report.verdict, verdict);
        let lookup = BoundThreads::new(t.cast(), evidence).snapshot("registry", "issuers", &pin);
        if missing.is_empty() {
            assert_eq!(verdict, Verdict::Valid);
            assert_eq!(lookup.unwrap().pin(), pin);
        } else {
            assert_eq!(verdict, Verdict::Unknown);
            assert_eq!(lookup.unwrap_err(), Verdict::Unknown);
        }
    };
    let mut by_root = Evidence::default();
    check(&by_root, &[cut.clone(), root.clone()]);
    by_root.insert_thread(r.thread_root().unwrap()).unwrap();
    check(&by_root, &[cut]);
    by_root
        .insert_snapshot(&pin, r.thread_snapshot("issuers").unwrap())
        .unwrap();
    check(&by_root, &[]);

    let mut by_cut = Evidence::default();
    by_cut
        .insert_snapshot(&pin, r.thread_snapshot("issuers").unwrap())
        .unwrap();
    check(&by_cut, &[root]);
    by_cut.insert_thread(r.thread_root().unwrap()).unwrap();
    check(&by_cut, &[]);
}

#[test]
fn signed_literal_cut_and_static_language_checks() {
    let d = install(SOURCE);
    let r = registry(&d, "season");
    let cut = r.thread_snapshot("issuers").unwrap();
    let pin = cut.pin().to_string();
    let pinned = CONSUMER.replace("(content :cut)", &format!("\"{pin}\""));
    let mut t = treasury(&d, &r, &pinned);
    t.receive(mint(t.root(), "irrelevant")).unwrap();
    assert_eq!(t.step().unwrap().state, Pending);
    t.provide_snapshot(&pin, cut).unwrap();
    assert_eq!(t.step().unwrap().state, Accepted);
    for bad in [
        "(thread undeclared issuers (at (content :cut)))",
        "(thread registry issuers (at (content :thread)))",
        "(thread registry issuers (at (content :witness)))",
        "(thread registry issuers (at \"bad\"))",
        "(thread registry issuers)",
        "(thread registry issuers (content :cut))",
        "(thread registry issuers (latest))",
    ] {
        let consumer = CONSUMER.replace("(thread registry issuers (at (content :cut)))", bad);
        let invalid = parse(&format!("(dialects {SOURCE} {consumer})")).unwrap();
        assert!(parse_and_install_dialect(&invalid).is_err(), "{bad}");
    }
}

#[test]
fn matching_text_cannot_authorise_a_mint() {
    let keys = install(SOURCE);
    let text = install(&SOURCE.replace(":who agent-key", ":who string"));
    assert_ne!(dialect_hash(&keys), dialect_hash(&text));
    let mut pins = Vec::new();
    for (d, who, ty, accepted) in [
        (&keys, "@alice", ScalarType::AgentKey, true),
        (&text, "\"@alice\"", ScalarType::Str, false),
    ] {
        let r = registry_with(d, "season", who);
        let cut = r.thread_snapshot("issuers").unwrap();
        assert_eq!(cut.element_type(), ty);
        match cut.values().next().unwrap() {
            Value::AgentKey(k) if accepted => assert_eq!(k.0, "@alice"),
            Value::Str(s) if !accepted => assert_eq!(s, "@alice"),
            v => panic!("lost state type {v:?}"),
        }
        let pin = cut.pin().to_string();
        let mut t = treasury(d, &r, CONSUMER);
        t.receive(mint(t.root(), &pin)).unwrap();
        assert_eq!(t.step().unwrap().state, Pending);
        t.provide_snapshot(&pin, cut).unwrap();
        let state = t.step().unwrap().state;
        if accepted {
            assert_eq!(state, Accepted);
        } else {
            assert!(matches!(state, Rejected(_)));
        }
        pins.push(pin);
    }
    assert_ne!(pins[0], pins[1]);
}

// A second language runs directly through CBCL with no Spindle machinery.
// The provider sees two local names, a typed goal slot and one private form.
struct Difference<'a>(&'a std::cell::Cell<usize>);

mod fixture;
impl Profiles for Difference<'_> {
    fn language(&self, name: &str, pin: &str, phase: Phase) -> Option<&LanguageModule> {
        assert_eq!(name, "difference");
        let module = fixture::module();
        assert_eq!(module.semantics(), pin);
        if phase == Phase::Verify {
            self.0.set(self.0.get() + 1);
        }
        Some(module)
    }
}

fn binding_cases(mut compare: impl FnMut(&str, char, usize)) {
    let d = install(SOURCE);
    let r = registry(&d, "season");
    let pin = r.thread_snapshot("issuers").unwrap().pin().to_string();
    let absent = cbcl_core::multihash::encode(&[0; 32]);
    let fixed = format!("(thread registry issuers (at \"{pin}\"))");
    let fixture_pin = fixture::module().semantics();
    let sources = [
        "people",
        "empty",
        "historical",
        &fixed,
        "(thread registry issuers (at (content :cut)))",
        "(thread registry other (at (content :cut)))",
        "unavailable",
        "(thread registry issuers (at (content :amount)))",
    ];
    let (header, _) = CONSUMER.split_once("(theory mint-policy").unwrap();
    for left in sources {
        for right in sources {
            for reverse in [false, true] {
                let mut forms = [
                    format!("(from {left} left)"),
                    format!("(from {right} right)"),
                ];
                if reverse {
                    forms.reverse();
                }
                for deliver in [false, true] {
                    for goal in ["GOAL", "(any (= 1 1) GOAL)", "(all (= 1 2) GOAL)"] {
                        let obligation = goal.replace("GOAL", "(verify eligible (allows ?sender))");
                        let policy = format!(
                            r#"{header}
                            (theory eligible (lang difference (semantics "{fixture_pin}" 5000000) {} (exclude right) {}))
                            (set people @alice) (set empty)
                            (set historical (snapshot "{pin}"))
                            (set unavailable (snapshot "{absent}"))
                            (witness (act mint) {obligation}))"#,
                            forms[0], forms[1]
                        );
                        let calls = std::cell::Cell::new(0);
                        let mut t = treasury_with(&d, &r, &policy, Difference(&calls));
                        if deliver {
                            t.provide_snapshot(&pin, r.thread_snapshot("issuers").unwrap())
                                .unwrap();
                        }
                        t.receive(mint(t.root(), &pin)).unwrap();
                        let verdict = match t.step().unwrap().state {
                            Accepted => 'V',
                            Pending => 'U',
                            Rejected(_) => 'I',
                        };
                        compare(
                            &format!(
                                "{left} / {right}, reverse={reverse}, delivered={deliver}, {goal}"
                            ),
                            verdict,
                            calls.get(),
                        );
                    }
                }
            }
        }
    }
}

#[test]
#[ignore = "requires the Lean build, run in proof CI"]
fn shared_from_matches_live_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessFromOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut expected = stdout.trim().chars();
    let mut count = 0;
    binding_cases(|label, verdict, calls| {
        assert_eq!(expected.next(), Some(verdict), "{label}");
        assert_eq!(
            expected.next(),
            char::from_digit(calls as u32, 10),
            "dispatch {label}"
        );
        count += 1;
    });
    assert_eq!(count, 768);
    assert_eq!(expected.next(), None);
}
