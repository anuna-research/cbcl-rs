//! Exercise the real WASM interpreter through public, authenticated-act replay.
use cbcl_core::{canonical::dialect_hash, dialect::Dialect, state::Act, store::ThreadId};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_evidence, Admission},
};
use cbcl_witness::{self as witness, Evidence, LanguageModule, Phase, Profiles, MAX_LANGUAGE_FUEL};

// Deliberately return the installed module even on a pin mismatch. Core
// must enforce selection independently of this host registry.
struct Registry(Option<LanguageModule>);
impl Profiles for Registry {
    fn language(&self, _: &str, _: &str, _: Phase) -> Option<&LanguageModule> {
        self.0.as_ref()
    }
}

fn compile(body: &str) -> LanguageModule {
    let wasm = wat::parse_str(format!(
        r#"(module
        (memory (export "memory") 1 256)
        (global $len (mut i32) (i32.const 0))
        (func (export "cbcl_buffer") (param i32) (result i32)
          local.get 0 global.set $len i32.const 0)
        (func (export "cbcl_run") (result i32) {body}))"#
    ))
    .unwrap();
    LanguageModule::new(&wasm).unwrap()
}

// For this fixture only the verifying request contains a 69-byte challenge.
// Validation always returns 2, so a failing evaluation is distinguishable.
fn guest(body: &str) -> LanguageModule {
    compile(&format!(
        "global.get $len i32.const 64 i32.lt_u if (result i32) i32.const 2 else {body} end"
    ))
}

fn policy(header: &str, goal: &str) -> String {
    format!(
        "(define d (cbcl) @a (extend mint (to) (tell to))
      (protocol (then begin mint)) (theory test-policy (lang test {header} (rule)))
      (witness (act mint) {goal}))"
    )
}
const GOAL: &str = "(verify test-policy (ok))";

fn install(pin: &str, fuel: i64, goal: &str) -> Dialect {
    let src = policy(&format!(r#"(semantics "{pin}" {fuel})"#), goal);
    parse_and_install_dialect(&parse(&src).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn check(d: &Dialect, registry: &Registry) -> char {
    check_with(d, registry, "()")
}

fn check_with(d: &Dialect, registry: &Registry, rows: &str) -> char {
    let src = format!("(signed @a (lang d (mint @b :thread t :caused-by begin :witness {rows})))");
    let act = Act::from_message(parse_message(&parse(&src).unwrap()).unwrap(), "@a").unwrap();
    let report = explain(d, registry, rows);
    let actual = match admit_with_evidence(
        d,
        &ThreadId("t".into()),
        &[],
        &act,
        &Evidence::default(),
        registry,
    ) {
        Admission::Accepted => 'V',
        Admission::Pending => 'U',
        Admission::Rejected(_) => 'I',
    };
    use witness::Verdict::*;
    assert_eq!(
        match report.verdict {
            Valid => 'V',
            Invalid => 'I',
            Unknown => 'U',
        },
        actual,
        "{report}"
    );
    assert_eq!(report.explanation.is_empty(), actual == 'V', "{report}");
    actual
}

fn explain(d: &Dialect, registry: &Registry, rows: &str) -> witness::VerificationReport {
    let src = format!("(signed @a (lang d (mint @b :thread t :caused-by begin :witness {rows})))");
    let msg = parse_message(&parse(&src).unwrap()).unwrap();
    witness::explain(
        d,
        &msg,
        &Default::default(),
        &cbcl_core::store::ContentHash(String::new()),
        &Evidence::default(),
        registry,
    )
}

#[test]
fn runner_selects_one_signed_abi() {
    assert!(!compile("i32.const 2").uses_signer());
    let module = wat::parse_str(
        r#"(module
        (func (export "cbcl_run_v2") (result i32) i32.const 2))"#,
    )
    .unwrap();
    assert!(LanguageModule::new(&module).unwrap().uses_signer());
    let ambiguous = wat::parse_str(
        r#"(module
        (func (export "cbcl_run") (export "cbcl_run_v2") (result i32) i32.const 2))"#,
    )
    .unwrap();
    assert!(LanguageModule::new(&ambiguous).is_err());
}

#[test]
fn canonical_pin_and_allowance_are_both_signed() {
    let yes = guest("i32.const 2");
    let no = guest("i32.const 0");
    let pin = yes.semantics();
    let d = install(pin, 100, GOAL);
    assert_ne!(dialect_hash(&d), dialect_hash(&install(pin, 101, GOAL)));
    assert_ne!(
        dialect_hash(&d),
        dialect_hash(&install(no.semantics(), 100, GOAL))
    );
    assert_eq!(check(&d, &Registry(None)), 'U');
    let missing = explain(&d, &Registry(None), "()");
    assert_eq!(
        missing.missing().cloned().collect::<Vec<_>>(),
        [witness::Dependency::Module(pin.into())]
    );
    assert_eq!(check(&d, &Registry(Some(no))), 'U');
    let header = format!(r#"(semantics "{pin}" 100)"#);
    for bad in [
        String::new(),
        "(semantics bad 1)".into(),
        r#"(semantics "f1220" 1)"#.into(),
        header.replace(pin, &pin.to_uppercase()),
        header.replace(" 100)", ")"),
        header.replace(" 100)", " 0)"),
        header.replace(" 100)", " -1)"),
        header.replace(" 100)", " 20000001)"),
        header.replace(" 100)", " 1 2)"),
        header.replace(" 100)", " \"1\")"),
        format!("{header} {header}"),
        format!("(rule) {header}"),
    ] {
        assert!(
            parse_and_install_dialect(&parse(&policy(&bad, GOAL)).unwrap()).is_err(),
            "{bad}"
        );
    }
    assert_eq!(check(&d, &Registry(Some(yes))), 'V');
}

fn predicate(pin: &str, fuel: i64, goal: &str) -> Result<Dialect, String> {
    let src = format!(
        r#"(define d (cbcl) @a (extend mint (to) (tell to))
          (protocol (then begin mint))
          (predicate permit (key) (lang test (semantics "{pin}" {fuel})))
          (witness (act mint) {goal}))"#
    );
    parse_and_install_dialect(&parse(&src).unwrap()).map(|r| r.get(1).unwrap().clone())
}

const PERMIT: &str = "(verify permit sender)";
const PROOF: &str = "((@a :permit (inline ok)))";

#[test]
fn a_predicate_needs_its_own_proof_and_the_same_metered_execution() {
    let yes = guest("i32.const 2");
    let spin = guest("(loop $spin br $spin) unreachable");
    assert!(predicate(yes.semantics(), 500, "(verify permit)").is_err());
    let d = predicate(yes.semantics(), 500, PERMIT).unwrap();
    let looping = predicate(spin.semantics(), 500, PERMIT).unwrap();
    let alternative =
        predicate(yes.semantics(), 500, "(any (verify permit sender) (= 1 1))").unwrap();
    // Every branch must be well-formed, even if the other branch is true.
    assert_eq!(check_with(&alternative, &Registry(None), PROOF), 'U');
    assert_eq!(check_with(&d, &Registry(None), PROOF), 'U');
    let wrong = Registry(Some(spin));
    assert_eq!(check_with(&d, &wrong, PROOF), 'U');
    assert_eq!(check_with(&looping, &wrong, PROOF), 'I');
    let installed = Registry(Some(yes));
    assert_eq!(check(&d, &installed), 'I');
    assert_eq!(check_with(&d, &installed, "((@a :test (inline ok)))"), 'I');
    assert_eq!(check_with(&d, &installed, PROOF), 'V');
}

#[test]
fn loops_traps_and_memory_limits_are_enforced() {
    let spin = "(loop $spin br $spin) unreachable";
    let validator = compile(spin);
    let d = install(validator.semantics(), 500, GOAL);
    assert!(witness::validate_with_profiles(&d, &Registry(Some(validator))).is_err());
    for body in [
        spin,
        "unreachable",
        "i32.const 999",
        "i32.const 300 memory.grow i32.const -1 i32.eq if unreachable end i32.const 2",
    ] {
        let module = guest(body);
        let d = install(module.semantics(), 500, GOAL);
        let registry = Registry(Some(module));
        witness::validate_with_profiles(&d, &registry).unwrap();
        assert_eq!(check(&d, &registry), 'I', "{body}");
        let report = explain(&d, &registry, "()");
        let reason = if body == spin {
            witness::Reason::FuelExhausted(500)
        } else if body == "i32.const 999" {
            witness::Reason::InvalidReturn
        } else {
            witness::Reason::Trap
        };
        assert_eq!(report.explanation[0].reason, reason, "{body}");
    }
    for text in [
        r#"(module (import "clock" "now" (func)))"#,
        "(module (func f32.const 0 f32.const 0 f32.div drop))",
        "(module (memory 1))",
        "(module (memory 1 257))",
        "(module (memory 1 65536))",
    ] {
        assert!(LanguageModule::new(&wat::parse_str(text).unwrap()).is_err());
    }
}

#[test]
fn whole_pass_cap_and_fresh_memory() {
    let m = guest("i32.const 4096 i32.load if unreachable end i32.const 4096 i32.const 1 i32.store i32.const 2");
    let many = |n| {
        install(
            m.semantics(),
            MAX_LANGUAGE_FUEL,
            &format!("(all {})", vec![GOAL; n].join(" ")),
        )
    };
    let (exact, over) = (many(5), many(6));
    let registry = Registry(Some(m));
    assert_eq!(check(&exact, &registry), 'V');
    assert_eq!(check(&exact, &registry), 'V');
    assert!(witness::validate_with_profiles(&over, &registry).is_err());
    assert_eq!(check(&over, &registry), 'I');
}

const BODIES: [&str; 6] = [
    "i32.const 2",
    "i32.const 1",
    "i32.const 0",
    "unreachable",
    "(loop $spin br $spin) unreachable",
    "i32.const 32 i32.const 42 i32.store i32.const 32 i32.load i32.const 40 i32.sub",
];

#[test]
fn fuel_is_inclusive_and_shared_with_the_buffer_function() {
    let m = guest(BODIES[5]);
    let pin = m.semantics().to_owned();
    let registry = Registry(Some(m));
    // Each trial receives a fresh store. Validation needs 10 and the
    // evaluation that writes and reads an integer needs 13 fuel units.
    for (fuel, validates, verdict) in [
        (9, false, 'I'),
        (10, true, 'I'),
        (12, true, 'I'),
        (13, true, 'V'),
    ] {
        let d = install(&pin, fuel, GOAL);
        assert_eq!(
            witness::validate_with_profiles(&d, &registry).is_ok(),
            validates
        );
        assert_eq!(check(&d, &registry), verdict);
    }
}

#[test]
fn expanded_occupancies_reserve_fuel_even_before_evidence_arrives() {
    use cbcl_core::{
        admission::{AdmissionGate, AdmissionState},
        message::Message,
        role::Endpoint,
        state::wire_address,
        store::ContentHash,
    };
    use cbcl_witness::AdmissionMonitor;
    struct Gate;
    impl AdmissionGate for Gate {
        fn authenticate(&self, m: &Message) -> Result<ContentHash, String> {
            Ok(ContentHash(wire_address(m)))
        }
    }
    for missing in [true, false] {
        for count in [5, 6] {
            let module = compile("i32.const 2");
            let pin = module.semantics();
            let from = if missing { "(from absent input)" } else { "" };
            let src = format!(
                r#"(define voting (cbcl) @a (roles (author (* reviewer)))
                (extend submit (to) :from author :to reviewer (tell to))
                (protocol (then begin submit))
                (set absent (snapshot "{pin}"))
                (theory test-policy (lang test (semantics "{pin}" {MAX_LANGUAGE_FUEL}) {from} (rule)))
                (witness cast (every r (role reviewer) (verify test-policy (ok ?subject)))))"#
            );
            let d = parse_and_install_dialect(&parse(&src).unwrap())
                .unwrap()
                .get(1)
                .unwrap()
                .clone();
            let keys = (0..count)
                .map(|i| format!("@r{i}"))
                .collect::<Vec<_>>()
                .join(" ");
            let root = format!(
                r#"(with-roles ((author @a) (reviewer {keys}))
                :dialect "{}" :witness () (signed @a (hello :thread t :caused-by begin)))"#,
                dialect_hash(&d)
            );
            let msg = parse_message(&parse(&root).unwrap()).unwrap();
            let endpoint = Endpoint {
                role: "author".into(),
                occupant: None,
            };
            let mut monitor =
                AdmissionMonitor::with_profiles(d, endpoint, msg, Gate, Registry(Some(module)))
                    .unwrap();
            let state = monitor.step().unwrap().state;
            if count > 5 {
                assert!(matches!(state, AdmissionState::Rejected(_)));
            } else if missing {
                assert_eq!(state, AdmissionState::Pending);
            } else {
                assert_eq!(state, AdmissionState::Accepted);
            }
        }
    }
}

#[test]
#[ignore = "requires lake build in lean-cbcl, run in proof CI"]
fn live_lean_agrees_on_pins_loops_traps_and_exact_fuel_boundaries() {
    let run = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessBudgetOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{} {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let output = String::from_utf8(run.stdout).unwrap();
    let mut expected = output.trim().chars();
    for body in BODIES {
        let module = guest(body);
        let pin = module.semantics().to_string();
        for registry in [
            Registry(Some(module)),
            Registry(Some(compile("unreachable"))),
            Registry(None),
        ] {
            for fuel in 1..=24 {
                let theory = install(&pin, fuel, GOAL);
                let predicate = predicate(&pin, fuel, PERMIT).unwrap();
                for (dialect, evidence) in [
                    (&theory, "()"),
                    (&theory, "((@a :test-policy (inline ok)))"),
                    (&predicate, "()"),
                    (&predicate, PROOF),
                ] {
                    let actual = if witness::validate_with_profiles(dialect, &registry).is_err() {
                        let report = explain(dialect, &registry, evidence);
                        assert_eq!(report.verdict, witness::Verdict::Invalid);
                        assert_eq!(
                            report.explanation[0].reason,
                            witness::Reason::FuelExhausted(fuel as u64)
                        );
                        'X'
                    } else {
                        check_with(dialect, &registry, evidence)
                    };
                    assert_eq!(
                        expected.next(),
                        Some(actual),
                        "{body}, fuel {fuel}, {evidence}"
                    );
                }
            }
        }
    }
    assert_eq!(expected.next(), None);
}

#[test]
fn explanation_observes_one_pass_and_never_fetches_for_inconclusive_reasoning() {
    use std::cell::Cell;
    struct Counted {
        module: LanguageModule,
        calls: Cell<usize>,
    }
    impl Profiles for Counted {
        fn language(&self, _: &str, _: &str, _: Phase) -> Option<&LanguageModule> {
            self.calls.set(self.calls.get() + 1);
            Some(&self.module)
        }
    }
    let registry = Counted {
        module: guest("i32.const 1"),
        calls: Cell::new(0),
    };
    let d = install(registry.module.semantics(), 100, GOAL);
    let src = "(signed @a (lang d (mint @b :thread t :caused-by begin :witness ())))";
    let msg = parse_message(&parse(src).unwrap()).unwrap();
    let report = witness::explain(
        &d,
        &msg,
        &Default::default(),
        &cbcl_core::store::ContentHash(String::new()),
        &Evidence::default(),
        &registry,
    );
    assert_eq!(registry.calls.get(), 2); // One validation, one evaluation.
    assert_eq!(report.verdict, witness::Verdict::Unknown);
    assert_eq!(report.missing().count(), 0);
    assert_eq!(report.explanation[0].reason, witness::Reason::Inconclusive);
}

#[test]
fn optional_guest_reason_is_bounded_and_cannot_change_the_verdict() {
    use witness::Reason;
    for (offset, code, expected) in [
        (
            4096,
            1,
            Reason::Adapter {
                code: 1,
                message: "fixed local label",
            },
        ),
        (4096, 0, Reason::Rejected),
        (4096, 99, Reason::Rejected),
        (-1, 1, Reason::Rejected),
    ] {
        let wasm = wat::parse_str(format!(
            r#"(module
            (memory (export "memory") 1 256)
            (global (export "cbcl_reason") i32 (i32.const {offset}))
            (global $len (mut i32) (i32.const 0))
            (func (export "cbcl_buffer") (param i32) (result i32)
              local.get 0 global.set $len i32.const 0)
            (func (export "cbcl_run") (result i32)
              i32.const 4096 i32.const {code} i32.store
              global.get $len i32.const 64 i32.lt_u
              if (result i32) i32.const 2 else i32.const 0 end))"#
        ))
        .unwrap();
        let raw = LanguageModule::new(&wasm).unwrap();
        let d = install(raw.semantics(), 500, GOAL);
        let labeled = LanguageModule::new(&wasm)
            .unwrap()
            .with_reasons(&["fixed local label"]);
        assert_eq!(raw.semantics(), labeled.semantics());
        assert_eq!(check(&d, &Registry(Some(raw))), 'I');
        let report = explain(&d, &Registry(Some(labeled)), "()");
        assert_eq!(report.verdict, witness::Verdict::Invalid);
        assert_eq!(report.explanation[0].reason, expected);
    }
}
