//! Fixture signatures. Real transports authenticate the full message first.
use cbcl_core::{canonical::dialect_hash, dialect::Dialect, state::Act, store::ThreadId};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit, admit_with_evidence, Admission},
};
use cbcl_spindle::Spindle;
use cbcl_witness::{self as witness, Evidence, NoProfiles, Profiles};
use Admission::*;

mod fixture;
const SPINDLE_PIN: &str = "f1220dea6a063d1863a337581a4c9e686c4ed85da37d4828810264d7aabe45797cf32";
const TREASURY: &str = include_str!("../examples/treasury.cbcl");

fn install(src: &str) -> Dialect {
    parse_and_install_dialect(&parse(src).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}
fn theory(forms: &str, goal: &str) -> Dialect {
    install(&format!(
        "(define treasury (cbcl) @council
        (extend mint (to amount) (tell to :amount amount))
        (protocol (then begin mint))
        (theory mint-policy (lang spindle (semantics \"{SPINDLE_PIN}\" 5000000) {forms}))
        (witness (act mint) (verify mint-policy {goal})))"
    ))
}
fn act(s: &str, key: &str) -> Act {
    Act::from_message(parse_message(&parse(s).unwrap()).unwrap(), key).unwrap()
}
fn mint(key: &str, data: &str) -> Act {
    act(
        &format!("(signed {key} (lang treasury (mint @room :thread t :caused-by begin {data})))"),
        key,
    )
}
fn check(d: &Dialect, a: &Act, objects: &Evidence, profiles: &dyn Profiles) -> Admission {
    admit_with_evidence(d, &ThreadId("t".into()), &[], a, objects, profiles)
}
fn result(d: &Dialect, key: &str) -> Admission {
    check(
        d,
        &mint(key, ":amount 9 :witness ()"),
        &Evidence::default(),
        &Spindle::new(),
    )
}

#[test]
fn signed_priority_binds_theory_and_query() {
    let d = install(TREASURY);
    assert_eq!(result(&d, "@alice"), Accepted);
    assert!(matches!(result(&d, "@bob"), Rejected(_)));
    let report = witness::explain(
        &d,
        &mint("@bob", ":amount 9 :witness ()").message,
        &Default::default(),
        &cbcl_core::store::ContentHash(String::new()),
        &Evidence::default(),
        &Spindle::new(),
    );
    assert_eq!(report.verdict, witness::Verdict::Invalid);
    assert!(
        report.to_string().contains("opposing conclusion"),
        "{report}"
    );
    assert!(report.to_string().contains("mint-policy"));
    let allow = install(&TREASURY.replace("(prefer freeze permit)", "(prefer permit freeze)"));
    assert_ne!(dialect_hash(&d), dialect_hash(&allow));
    assert_eq!(result(&allow, "@bob"), Accepted);
    let changed = install(&TREASURY.replace("(may (mint ?sender))", "(must (mint ?sender))"));
    assert_ne!(dialect_hash(&d), dialect_hash(&changed));
    assert_ne!(result(&changed, "@alice"), Accepted);
    let a = mint("@alice", ":amount 9 :witness ()");
    assert_eq!(check(&d, &a, &Evidence::default(), &NoProfiles), Pending);
    let forged = Act::from_message(a.message, "@bob").unwrap();
    assert!(matches!(
        check(&d, &forged, &Evidence::default(), &Spindle::new()),
        Rejected(_)
    ));
}

#[test]
fn typed_slots_are_values_and_cannot_add_rules() {
    let d = theory(
        "(predicate pay ((from symbol) (to symbol) (amount integer)))
        (given (may (pay @alice @bob 9)))",
        "(may (pay ?sender ?recipient ?amount))",
    );
    let trial = |fields: &str| {
        check(
            &d,
            &mint("@alice", fields),
            &Evidence::default(),
            &Spindle::new(),
        )
    };
    assert_eq!(trial(":recipient @bob :amount 9 :witness ()"), Accepted);
    // The theory binds ?sender to the authenticated key in both directions.
    assert_eq!(
        trial(":sender @mallory :recipient @bob :amount 9 :witness ()"),
        Accepted
    );
    let spoof = mint(
        "@mallory",
        ":sender @alice :recipient @bob :amount 9 :witness ()",
    );
    // No fact grants or denies Mallory this payment.
    assert_eq!(
        check(&d, &spoof, &Evidence::default(), &Spindle::new()),
        Pending
    );
    let denied = theory(
        "(given (may (pay @alice @bob 9))) (given (forbidden (pay @mallory @bob 9)))",
        "(may (pay ?sender ?recipient ?amount))",
    );
    assert!(matches!(
        check(&denied, &spoof, &Evidence::default(), &Spindle::new()),
        Rejected(_)
    ));
    for fields in [
        ":recipient @bob :amount 8 :witness ()",
        ":recipient @mallory :amount 9 :witness ()",
        ":recipient @bob :amount 9",
        ":amount 9 :witness ()",
        ":recipient @bob :amount \"9\" :witness ()",
        ":recipient @bob :amount (given (may (pay @alice @bob 9))) :witness ()",
        ":recipient @bob :amount 9 :witness ((@alice :mint-policy (inline (given yes))))",
    ] {
        assert_ne!(trial(fields), Accepted, "{fields}");
    }
    let forged = mint(
        "@mallory",
        ":amount 9 :witness ((@mallory :mint-policy (inline (given (accredited @mallory)))))",
    );
    assert!(matches!(
        check(
            &install(TREASURY),
            &forged,
            &Evidence::default(),
            &Spindle::new()
        ),
        Rejected(_)
    ));
}

#[test]
fn invalid_programs_are_rejected_even_in_unused_branches() {
    for old in [
        "(import suspended frozen)",
        "(import-keys suspended frozen)",
    ] {
        let obsolete = install(&TREASURY.replace("(from frozen suspended)", old));
        assert!(witness::validate_with_profiles(&obsolete, &Spindle::new()).is_err());
    }
    for bad in [
        "(given (accredited ?unbound))",
        "(predicate accredited ((x key)))",
        "(predicate accredited ((x symbol))) (given (accredited 42))",
        "(normally r foo (accredited ?unknown))",
        "(prefer a b)",
        "(normally a () (accredited @alice)) (normally b () y) (normally c () z) (prefer a b) (prefer b c) (prefer c a)",
        "(always cmp (> 2 1) (accredited @alice))",
        "(normally a () (accredited @alice)) (normally a () x)",
        "(predicate accredited ((a symbol) (b integer))) (from data accredited)",
        "(from data normally)",
        "(claims remote (given (accredited @alice)))",
    ] {
        let d = install(&format!(
            "(define treasury (cbcl) @council (extend mint (to) (tell to))
           (protocol (then begin mint)) (set data @alice) (theory mint-policy (lang spindle (semantics \"{SPINDLE_PIN}\" 5000000) {bad}))
           (witness (act mint) (any (= 1 1) (verify mint-policy (accredited ?sender)))))"
        ));
        assert!(
            witness::validate_with_profiles(&d, &Spindle::new()).is_err(),
            "{bad}"
        );
        assert!(matches!(result(&d, "@alice"), Rejected(_)), "{bad}");
    }
    for bad in [
        "(lang spindle)",
        "(lang spindle (given x)) (lang spindle (given y))",
        "(verify mint-policy 1)",
        "(lang other (given y))",
    ] {
        let text = format!(
            "(define treasury (cbcl) @council (extend mint (to) (tell to))
             (protocol (then begin mint)) {bad}
             (witness (act mint) (verify mint-policy (may (mint ?sender)))))"
        );
        assert!(
            parse_and_install_dialect(&parse(&text).unwrap()).is_err(),
            "{bad}"
        );
    }
    for invalid in ["?thread", "?witness", "?caused-by", "?from", "?"] {
        assert!(
            parse_and_install_dialect(&parse(&TREASURY.replace("?sender", invalid)).unwrap())
                .is_err()
        );
    }
}

#[test]
fn language_composition_and_terminal_conflict() {
    // A declared predicate without any facts or rules has no tagged result.
    let empty = theory("(predicate mint ((h symbol)))", "(may (mint ?sender))");
    assert_eq!(result(&empty, "@alice"), Pending);
    let d = theory(
        "(given (may (mint @alice))) (given (forbidden (mint @alice)))",
        "(may (mint ?sender))",
    );
    assert!(matches!(result(&d, "@alice"), Rejected(_)));
    // An unknown module cannot validate its part of the signed dialect.
    for op in ["all", "any"] {
        let src = TREASURY
            .replace(
                "(witness mint",
                &format!("(theory alternative (lang other :pin \"{SPINDLE_PIN}\" :fuel 5000000 (given ready))) (witness mint"),
            )
            .replace(
                "(mint-policy (may (mint ?sender)))",
                &format!("({op} (alternative (ready)) (mint-policy (may (mint ?sender))))"),
            );
        assert_eq!(result(&install(&src), "@alice"), Pending);
    }
}

#[test]
fn pinned_suspensions_must_arrive_before_a_decision() {
    let source = install(
        "(define registry (cbcl) @council
        (extend start (to) (tell to)) (extend freeze (to who) (tell to :who who))
        (shape freeze (require :who agent-key))
        (protocol (then begin start freeze))
        (state (suspensions (values freeze :who))))",
    );
    let start = act(
        "(lang registry (start @room :thread season :caused-by begin))",
        "@council",
    );
    let freeze = act(
        &format!(
            "(lang registry (freeze @room :thread season :caused-by {}
             :replaces () :who @alice))",
            start.address
        ),
        "@council",
    );
    let acts = [start, freeze];
    for (i, a) in acts.iter().enumerate() {
        assert_eq!(
            admit(&source, &ThreadId("season".into()), &acts[..i], a),
            Accepted
        );
    }
    let snapshot =
        |n| witness::state_snapshot(&source, "season", &acts[..n], "suspensions").unwrap();
    let pinned = |pin: &str| {
        install(&TREASURY.replace(
            "(set frozen @bob)",
            &format!("(set frozen (snapshot \"{pin}\"))"),
        ))
    };
    let prior = snapshot(1);
    let later = snapshot(2);
    let (first, second) = (prior.pin().to_string(), later.pin().to_string());
    let (before, after) = (pinned(&first), pinned(&second));
    let mut db = Evidence::default();
    let a = mint("@alice", ":amount 9 :witness ()");
    let eval = |d: &Dialect, db: &Evidence| check(d, &a, db, &Spindle::new());
    // Interpret an incompatible sort only after all inputs resolve.
    let mixed = install(&format!(
        "(define treasury (cbcl) @council (extend mint (to) (tell to))
         (protocol (then begin mint)) (set malformed 7) (set frozen (snapshot \"{first}\"))
         (theory mint-policy (lang spindle (semantics \"{SPINDLE_PIN}\" 5000000) (predicate mint ((who symbol))) (from malformed mint) (from frozen suspended)))
         (witness mint (mint-policy (mint ?sender))))"
    ));
    assert_eq!(eval(&mixed, &db), Pending);
    assert_eq!(eval(&before, &db), Pending);
    assert!(db.insert_snapshot(&first, snapshot(2)).is_err());
    db.insert_snapshot(&first, prior).unwrap();
    assert!(matches!(eval(&mixed, &db), Rejected(_)));
    assert_eq!(eval(&before, &db), Accepted);
    assert_eq!(eval(&after, &db), Pending);
    db.insert_snapshot(&second, later).unwrap();
    assert!(matches!(eval(&after, &db), Rejected(_)));
    assert_eq!(eval(&before, &db), Accepted);
}

#[test]
fn unknown_adapter_cannot_run_by_theory_name_or_pin_alone() {
    let d = install(&TREASURY.replace("lang spindle", "lang arbitrary"));
    let a = mint("@alice", ":amount 9 :witness ()");
    assert_eq!(
        check(&d, &a, &Evidence::default(), &Spindle::new()),
        Pending
    );
}

#[test]
fn spindle_modal_lean_equivalence() {
    // Generated by SpindleBridge.lean from the actual upstream modal closure.
    // Rust independently parses, binds and grounds each policy and admits the act.
    let mut seen = std::collections::BTreeSet::new();
    for line in include_str!("data/modal.txt").lines() {
        let words: Vec<_> = line.split_whitespace().collect();
        let [grant, ban, priority, issued, suspended, expected] = words.as_slice() else {
            panic!("{line}")
        };
        assert!(seen.insert((*grant, *ban, *priority, *issued, *suspended)));
        let order = match *priority {
            "0" => "",
            "1" => "(prefer grant ban)",
            "2" => "(prefer ban grant)",
            _ => panic!(),
        };
        let fact = if *issued == "true" {
            "(given (document @alice))"
        } else {
            ""
        };
        let freeze = if *suspended == "true" {
            "(given (suspended @alice))"
        } else {
            ""
        };
        let d = theory(
            &format!(
                "{fact} {freeze}
            (always recognise (document ?h) (accredited ?h))
            ({grant} grant (accredited ?h) (may (mint ?h)))
            ({ban} ban (suspended ?h) (forbidden (mint ?h)))
            {order}"
            ),
            "(may (mint ?sender))",
        );
        let got = match result(&d, "@alice") {
            Accepted => "accepted",
            Pending => "pending",
            Rejected(_) => "rejected",
        };
        assert_eq!(got, *expected, "{line}");
    }
    assert_eq!(seen.len(), 108);
}

#[test]
fn scoped_cast_and_two_language_dispatch() {
    use cbcl_core::{
        admission::{AdmissionGate, AdmissionState},
        message::Message,
        role::Endpoint,
        state::wire_address,
        store::ContentHash,
    };
    use cbcl_witness::AdmissionMonitor;
    use cbcl_witness::{LanguageModule, Phase};
    struct Auth;
    impl AdmissionGate for Auth {
        fn authenticate(&self, m: &Message) -> Result<ContentHash, String> {
            Ok(ContentHash(wire_address(m)))
        }
    }
    struct Council;
    impl Profiles for Council {
        fn language(&self, name: &str, _: &str, _: Phase) -> Option<&LanguageModule> {
            (name == "council").then(fixture::module)
        }
    }
    let evaluate = |second: &str| {
        let fixture_pin = fixture::module().semantics();
        let d = install(&format!(
            "(define cast-test (cbcl) @council
            (roles (author (* reviewer)))
            (extend submit (to) :from author :to reviewer (tell to))
            (protocol (then begin submit))
            (theory reviewers (lang spindle (semantics \"{SPINDLE_PIN}\" 5000000) (given (eligible @b)) (given (eligible @c))))
            (theory approval (lang council (semantics \"{fixture_pin}\" 5000000) (authority @a)))
            (witness cast (all (verify approval (authorised ?sender))
              (every r (role reviewer) (verify reviewers (eligible ?subject))))))",
        ));
        let root = parse_message(
            &parse(&format!(
                "(with-roles ((author @a) (reviewer @b {second}))
            :dialect \"{}\" :witness () (signed @a (hello :thread t :caused-by begin)))",
                dialect_hash(&d)
            ))
            .unwrap(),
        )
        .unwrap();
        let endpoint = Endpoint {
            role: "author".into(),
            occupant: None,
        };
        let mut monitor =
            AdmissionMonitor::with_profiles(d, endpoint, root, Auth, Spindle(Council)).unwrap();
        monitor.step().unwrap().state
    };
    assert_eq!(evaluate("@c"), AdmissionState::Accepted);
    assert_ne!(evaluate("@outsider"), AdmissionState::Accepted);
}

#[test]
fn finite_expansion_and_referenced_attachments() {
    let src = (0..17)
        .map(|i| format!("(given (entry {i}))"))
        .collect::<Vec<_>>()
        .join(" ");
    let d = theory(
        &format!("{src} (always combine (and (entry ?x) (entry ?y)) (allowed ?x ?y))"),
        "(allowed 1 2)",
    );
    assert!(matches!(result(&d, "@alice"), Rejected(_)));
    let d = install(TREASURY);
    let rows = parse("()").unwrap();
    let pin = witness::address(&rows);
    let a = mint("@alice", &format!(":amount 9 :witness (ref \"{pin}\")"));
    let mut db = Evidence::default();
    assert_eq!(check(&d, &a, &db, &Spindle::new()), Pending);
    db.insert(&pin, rows).unwrap();
    assert_eq!(check(&d, &a, &db, &Spindle::new()), Accepted);
}

// Exercise the public parser, admission path, set fold, snapshot store, adapter
// and real engine. Two distinct acts may contribute the same set member.
fn typed_cases(mut compare: impl FnMut(&str, char)) {
    let candidate = mint("@alice", ":amount 9 :witness ()");
    for (column, members) in [
        ("agent-key", ["@alice", "@bob", "@alice"]),
        ("integer", ["7", "-1", "7"]),
        ("string", ["\"@alice\"", "\"@bob\"", "\"@alice\""]),
        ("bool", ["#t", "#f", "#t"]),
    ] {
        let source = install(&format!(
            "(define registry (cbcl) @council
            (extend start (to) (tell to)) (extend record (to v) (tell to :v v))
            (shape record (require :v {column}))
            (protocol (then begin start record))
            (state (entries (set-union record :v))))"
        ));
        let start = act(
            "(lang registry (start @room :thread season :caused-by begin))",
            "@council",
        );
        for mask in 0..8 {
            let mut acts = vec![start.clone()];
            for (i, value) in members.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    acts.push(act(&format!("(lang registry (record @room{i} :thread season :caused-by {} :v {value}))", start.address), "@council"));
                }
            }
            for (i, a) in acts.iter().enumerate() {
                assert_eq!(
                    admit(&source, &ThreadId("season".into()), &acts[..i], a),
                    Accepted
                );
            }
            let snapshot = witness::state_snapshot(&source, "season", &acts, "entries").unwrap();
            assert_eq!(snapshot.element_type().as_str(), column);
            let pin = snapshot.pin().to_string();
            let mut supplied = Evidence::default();
            supplied.insert_snapshot(&pin, snapshot).unwrap();
            for sort in ["symbol", "integer", "any"] {
                let key = if sort == "integer" || (sort == "any" && column == "integer") {
                    "7"
                } else {
                    "@alice"
                };
                for unconditional in [false, true] {
                    let rule = if unconditional {
                        "(given (approved @alice))".to_string()
                    } else {
                        format!("(always issue (eligible {key}) (approved @alice))")
                    };
                    let d = install(&format!(
                        r#"(define treasury (cbcl) @council
                        (extend mint (to amount) (tell to :amount amount))
                        (protocol (then begin mint))
                        (set data (snapshot "{pin}"))
                        (theory mint-policy (lang spindle (semantics "{SPINDLE_PIN}" 5000000) (predicate eligible ((who {sort}))) (from data eligible) {rule}))
                        (witness (act mint) (verify mint-policy (approved ?sender))))"#
                    ));
                    for (present, db) in [(false, &Evidence::default()), (true, &supplied)] {
                        let result = match check(&d, &candidate, db, &Spindle::new()) {
                            Pending => 'U',
                            Accepted => 'V',
                            Rejected(_) => 'I',
                        };
                        let label = format!("{column}/{mask}/{sort}/{unconditional}/{present}");
                        let compatible = matches!(
                            (column, sort),
                            ("agent-key", "symbol" | "any") | ("integer", "integer" | "any")
                        );
                        let expected = if !present {
                            'U'
                        } else if compatible && (unconditional || mask & 5 != 0) {
                            'V'
                        } else {
                            'I'
                        };
                        assert_eq!(result, expected, "{label}");
                        compare(&label, result);
                    }
                }
            }
        }
    }
}

#[test]
fn typed_state_bindings() {
    typed_cases(|_, _| {});
}

#[test]
#[ignore = "requires the Lean build, run in proof CI"]
fn typed_state_matches_live_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessStateOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let result = String::from_utf8(output.stdout).unwrap();
    let mut expected = result.trim().chars();
    let mut count = 0;
    typed_cases(|label, actual| {
        assert_eq!(Some(actual), expected.next(), "{label}");
        count += 1;
    });
    assert_eq!(count, 384);
    assert_eq!(expected.next(), None);
}

#[test]
fn unpinned_language_cannot_be_installed() {
    let src = "(define treasury (cbcl) @council
        (extend mint (to amount) (tell to :amount amount))
        (protocol (then begin mint))
        (theory mint-policy (lang spindle (given ok))) (witness (act mint) (verify mint-policy (ok))))";
    assert!(parse_and_install_dialect(&parse(src).unwrap()).is_err());
}

#[test]
fn two_theories_share_one_interpreter_and_keep_their_inputs_local() {
    let pin = cbcl_spindle::module().semantics();
    let source = format!(
        r#"(define treasury (cbcl) @council
        (extend mint (to amount) (tell to :amount amount))
        (protocol (then begin mint))
        (set alice @alice)
        (set bob @bob)
        (theory retail
          (lang spindle (semantics "{pin}" 5000000)
            (from alice eligible)
            (normally permit (eligible ?h) (may (mint ?h)))))
        (theory wholesale
          (lang spindle (semantics "{pin}" 5000000)
            (from bob eligible)
            (normally permit (eligible ?h) (may (mint ?h)))))
        (witness (act mint) (verify retail (may (mint ?sender)))))"#
    );
    let retail = install(&source);
    let wholesale = install(&source.replace("verify retail", "verify wholesale"));
    assert_ne!(dialect_hash(&retail), dialect_hash(&wholesale));
    for (selected, other, who) in [
        (&retail, &wholesale, "@alice"),
        (&wholesale, &retail, "@bob"),
    ] {
        assert_eq!(result(selected, who), Accepted);
        assert_ne!(result(other, who), Accepted);
        assert_eq!(result(selected, who), Accepted);
    }
    let both = install(&source.replace(
        "(verify retail (may (mint ?sender)))",
        "(all (verify retail (may (mint ?sender))) (verify wholesale (may (mint ?sender))))",
    ));
    assert_ne!(result(&both, "@alice"), Accepted);
    assert_ne!(result(&both, "@bob"), Accepted);
    for bad in [
        source.replace("theory wholesale", "theory retail"),
        source.replace("theory wholesale", "predicate retail (x)"),
        source.replace("verify retail", "verify spindle"),
        source.replace("verify retail", "lang spindle"),
        source.replace("verify retail (may (mint ?sender))", "verify retail sender"),
        source.replace(
            "verify retail (may (mint ?sender))",
            "verify retail (q) (q)",
        ),
        source.replace("verify retail (may (mint ?sender))", "verify retail"),
        source.replace("theory retail", "theory ?sender"),
    ] {
        assert!(
            parse_and_install_dialect(&parse(&bad).unwrap()).is_err(),
            "{bad}"
        );
    }
}
