//! The oracle checks installed dialects, not a second Rust implementation
//! of the support compiler. It assigns fixed IDs to the free local tests.
use cbcl_core::{escrow::Ownership, multihash::encode};
use cbcl_parser::analyse_coordination as analyse;
use cbcl_witness::coordination::{
    safe_split, CertificationPlan, EvidencePlan, Input, Requirement, Selector, Subject,
};

const QUORUM: &str = include_str!("../../../dialects/example-quorum-coin.cbcl");
const TICKETS: &str = include_str!("../../../dialects/example-collective-tickets.cbcl");
const COIN: &str = include_str!("../../../dialects/example-coin.cbcl");

fn fixture(expr: &str) -> String {
    let a = encode(&[1; 32]);
    let b = encode(&[2; 32]);
    let pin = encode(&[3; 32]);
    format!(
        r#"(define records (cbcl) @author
      (extend publish (to) (tell to))
      (protocol (then begin publish))
      (set first (snapshot "{a}"))
      (set second (snapshot "{b}"))
      (predicate permit (who) (lang demo :pin "{pin}" :fuel 1000 (from first sources)))
      (witness publish {expr}))"#
    )
}

fn plan(expr: &str) -> EvidencePlan {
    let mut report = analyse(&fixture(expr), None).unwrap();
    report
        .acts
        .remove("publish")
        .unwrap()
        .witness
        .evidence
        .unwrap()
}

const LEAVES: [&str; 6] = [
    "(= 1 1)",
    "(= 1 2)",
    "(= (context act signer) @alice)",
    "(member (context act signer) first)",
    "(member (context act signer) second)",
    "(permit (context act signer))",
];

#[test]
fn least_success_and_least_decision_are_different() {
    let [yes, no, local, a, b, permit] = LEAVES;
    let either = plan(&format!("(any {a} {b})"));
    assert_eq!(either.minimum_success, Some(1));
    assert_eq!(either.decision.len(), 2);
    for &i in &either.decision {
        let (positive, negative) = either.counterexample(i).unwrap();
        assert!(positive.contains(&i));
        assert!(!negative.contains(&i));
        assert!(either
            .alternatives
            .iter()
            .all(|row| !row.iter().all(|atom| negative.contains(atom))));
    }
    assert_eq!(either.minimum_with(|_| true), Some(0));
    let conditional = plan(&format!("(any {a} {local})"));
    assert_eq!(conditional.minimum_success, Some(0));
    assert_eq!(conditional.decision.len(), 1);
    let shared = plan(&format!("(all {a} {permit})"));
    assert_eq!(shared.minimum_success, Some(2));
    assert_eq!(shared.decision.len(), 2);
    let dominated = plan(&format!("(any {a} (all {a} {b}))"));
    assert_eq!(dominated, plan(a));
    let always = plan(&format!("(any {yes} {permit})"));
    assert_eq!(always.minimum_success, Some(0));
    assert!(always.atoms.is_empty());
    let never = analyse(&fixture(&format!("(all {no} {permit})")), None).unwrap();
    assert_eq!(
        never.acts["publish"].witness.requirement,
        Requirement::Impossible
    );
    assert_eq!(
        never.acts["publish"]
            .witness
            .evidence
            .as_ref()
            .unwrap()
            .minimum_success,
        None
    );
}

#[test]
fn projections_keep_pins_and_selectors_and_cast_is_not_charged_per_act() {
    let source = include_str!("../../cbcl-spindle/examples/accreditation.cbcl");
    let leaf = include_str!("../../cbcl-spindle/examples/thread-treasury.cbcl");
    let text = format!("(dialects {source} {leaf})");
    assert!(analyse(leaf, None)
        .unwrap_err()
        .contains("unknown thread dialect"));
    let report = analyse(&text, None).unwrap();
    assert_eq!(
        report,
        analyse(&cbcl_parser::define_text_str(&text).unwrap(), None).unwrap()
    );
    let pin = analyse(source, None).unwrap().pin;
    let roots = report.cast.unwrap().evidence.unwrap();
    assert_eq!(
        roots.atoms,
        [Input::Root {
            alias: "registry".into(),
            dialect: pin
        }]
    );
    let act = &report.acts["mint"].witness;
    assert_eq!(act.requirement, Requirement::Unknown);
    assert_eq!(report.verifiers["mint-policy"].adapter, "spindle");
    let p = act.evidence.as_ref().unwrap();
    assert_eq!(p.decision.len(), 1);
    assert_eq!(
        p.atoms[p.decision[0]],
        Input::Projection {
            alias: "registry".into(),
            field: "issuers".into(),
            cut: Selector::Content("cut".into())
        }
    );
    let fixed = encode(&[8; 32]);
    let text = text.replace("(at :cut)", &format!(r#"(at "{fixed}")"#));
    let literal = analyse(&text, None).unwrap();
    assert!(literal.acts["mint"]
        .witness
        .evidence
        .as_ref()
        .unwrap()
        .atoms
        .iter()
        .any(|a| matches!(a, Input::Projection { cut: Selector::Pin(p), .. } if p == &fixed)));
    assert_ne!(literal.pin, report.pin);
}

#[test]
fn per_subject_inputs_and_unresolved_cardinality_are_explicit() {
    let report = analyse(
        include_str!("../../cbcl-vc/examples/peer-review.cbcl"),
        None,
    )
    .unwrap();
    let scope = report.cast.unwrap();
    assert_eq!(scope.requirement, Requirement::Unknown);
    assert!(scope.unknown.iter().any(|s| s.contains("per-subject")));
    assert!(scope
        .evidence
        .unwrap()
        .atoms
        .contains(&Input::Presentation {
            verifier: "researcher".into(),
            subject: Subject::Cast,
        }));
    assert_eq!(
        report.acts["review"].witness.requirement,
        Requirement::Local
    );
}

#[test]
fn report_never_uses_partial_expansion_or_a_forged_pin() {
    let terms: Vec<_> = (0..17)
        .map(|i| format!("(any (= (context act signer) @a{i}) (= (context act signer) @b{i}))"))
        .collect();
    let text = fixture(&format!("(all {})", terms.join(" ")));
    let scope = &analyse(&text, None).unwrap().acts["publish"].witness;
    assert_eq!(scope.requirement, Requirement::Unknown);
    assert!(scope.evidence.is_none());
    assert!(scope.unknown.iter().any(|s| s.contains("expansion limit")));
    let forged = fixture("(= 1 1)").replace("(cbcl) @author", "(cbcl) @author (:hash \"wrong\")");
    assert!(analyse(&forged, None)
        .unwrap_err()
        .contains("declared :hash"));
}

#[test]
fn resource_coordination_is_per_operation_and_rosters_are_checked() {
    let report = analyse(COIN, None).unwrap();
    let pay = &report.acts["pay"].resources[0];
    assert_eq!(pay.certification, CertificationPlan::HostGate);
    assert_eq!(pay.ownership, Ownership::Account);
    assert_eq!(pay.effect, "transfer rights");
    assert!(report.acts["open"].resources.is_empty());
    assert_eq!(
        analyse(QUORUM, None).unwrap().acts["pay"].resources[0].certification,
        CertificationPlan::InstanceRoster
    );
    let fixed = QUORUM.replace("quorum-budget)", "quorum-budget (faults 1))");
    assert_eq!(
        analyse(&fixed, None).unwrap().acts["pay"].resources[0].certification,
        CertificationPlan::Quorum {
            validators: 4,
            faults: 1,
            signatures: 3,
            needs_roster: true
        }
    );
    assert!(analyse(&fixed, Some(&["@v0".into()])).is_err());
    let report = analyse(TICKETS, None).unwrap();
    let tickets = &report.acts["sell"].resources[0];
    assert_eq!(tickets.ownership, Ownership::Collective);
    assert_eq!(
        tickets.certification,
        CertificationPlan::Quorum {
            validators: 4,
            faults: 1,
            signatures: 3,
            needs_roster: false,
        }
    );
    let bad = ["@v0".into(), "@v1".into(), "@v2".into(), "@v4".into()];
    assert!(analyse(TICKETS, Some(&bad)).is_err());
    assert!(analyse(QUORUM, Some(&["@v0".into(), "@v0".into()])).is_err());
    assert!(safe_split(100, 60, 40));
    assert!(!safe_split(100, 60, 41));
    assert!(!safe_split(u128::MAX, u128::MAX, 1));
}

#[test]
fn thresholds_and_freezes_are_reads_not_extra_votes() {
    let text = "(define tally (cbcl) @host
      (roles (owner))
      (extend open (to) :from owner :to owner (tell to))
      (extend vote (to) :from owner :to owner (tell to))
      (extend close (to) :from owner :to owner (tell to))
      (protocol (then begin open) (then open (repeat 3 vote) close))
      (state (arrivals (count vote))
        (threshold ready arrivals (count 2))
        (freeze arrivals close fault)))";
    let report = analyse(text, None).unwrap();
    assert_eq!(report.state.thresholds["ready"], "arrivals (count 2)");
    assert_eq!(report.state.fields["arrivals"].mode, "grow-only carrier");
    assert_eq!(report.acts["close"].freezes, ["arrivals"]);
    assert!(report.acts["vote"].resources.is_empty());
    assert_eq!(report.acts["vote"].predecessors.len(), 3);
    let pact = analyse(include_str!("../../../dialects/pact.cbcl"), None).unwrap();
    assert_eq!(
        pact.acts["request-policy"].predecessors["request-policy"].alternatives,
        [vec!["prefer", "propose-choreography"]]
    );
}

#[test]
fn first_fan_in_sets_the_type_minimum_and_cast_coverage_is_separate() {
    let text = "(define tally (cbcl) @host
      (roles (owner (* voter)))
      (extend open (to) :from owner :to (owner voter) (tell to))
      (extend ballot (to) :from voter :to owner (tell to))
      (extend receipt (to) :from owner :to owner (tell to))
      (extend notice (to) :from owner :to owner (tell to))
      (extend finish (to) :from owner :to owner (tell to))
      (protocol (then begin open ballot) (then begin receipt) (then begin notice)
         (then (all ballot receipt notice) finish)))";
    let report = analyse(text, None).unwrap();
    let direct = &report.acts["finish"].predecessors["finish"];
    assert_eq!(direct.minimum_types, Some(3));
    assert_eq!(direct.alternatives, [vec!["ballot", "notice", "receipt"]]);
    assert_eq!(direct.indexed_senders["ballot"], "voter");
    assert_eq!(direct.indexed_senders.len(), 1);
    // Two disjoint groups in a role-free protocol. The second would
    // suggest a cheaper route, but the causal verifier never consults it.
    let other = "(define paths (cbcl) @host
       (extend aa (to) (tell to)) (extend bb (to) (tell to)) (extend cc (to) (tell to))
       (extend dd (to) (tell to)) (extend ee (to) (tell to)) (extend finish (to) (tell to))
       (protocol (then begin aa) (then begin bb) (then begin cc) (then begin dd) (then begin ee)
                 (then (all aa bb cc) finish) (then (all dd ee) finish)))";
    assert_eq!(
        analyse(other, None).unwrap().acts["finish"].predecessors["finish"].minimum_types,
        Some(3)
    );
    assert_eq!(
        report.acts["open"].predecessors["open"].minimum_types,
        Some(0)
    );
}

// Only the numbering differs between the installed report and the Lean
// generator. Preserve local guards when comparing complete positive rows.
fn encode_plan(p: &EvidencePlan, leaves: &[usize]) -> String {
    let mut checks = Vec::new();
    for &i in leaves {
        if i >= 2 && !checks.contains(&(i - 2)) {
            checks.push(i - 2);
        }
    }
    let slot = |atom: &Input| -> usize {
        match atom {
            Input::Check { index, .. } => checks[*index - 1],
            Input::Snapshot { pin } if pin == &encode(&[1; 32]) => 4,
            Input::Snapshot { pin } if pin == &encode(&[2; 32]) => 5,
            Input::Presentation {
                verifier,
                subject: Subject::Sender,
            } if verifier == "permit" => 6,
            x => panic!("unexpected atom {x:?}"),
        }
    };
    let mask = |row: &[usize]| {
        row.iter()
            .fold(0usize, |m, &i| m | (1 << slot(&p.atoms[i])))
    };
    let mut rows: Vec<_> = p.alternatives.iter().map(|r| mask(r)).collect();
    rows.sort_unstable();
    let needed = mask(&p.decision);
    let prices: Vec<_> = (0..8)
        .map(|cache| {
            p.minimum_with(|atom| cache & (1 << (slot(atom) - 4)) != 0)
                .unwrap_or(9)
        })
        .collect();
    format!("{rows:?}|{needed}|{prices:?}")
}

#[test]
#[ignore = "run with the live Lean oracle in proof CI"]
fn installed_plans_match_live_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "CoordinationOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut expected = stdout.lines();
    let mut compare = |expr: String, ids: &[usize]| {
        let p = plan(&expr);
        assert_eq!(encode_plan(&p, ids), expected.next().unwrap(), "{expr}");
    };
    for (i, a) in LEAVES.iter().enumerate() {
        for (j, b) in LEAVES.iter().enumerate() {
            for (k, c) in LEAVES.iter().enumerate() {
                for left in ["all", "any"] {
                    for right in ["all", "any"] {
                        compare(format!("({left} ({right} {a} {b}) {c})"), &[i, j, k]);
                        compare(format!("({left} {a} ({right} {b} {c}))"), &[i, j, k]);
                    }
                }
            }
        }
    }
    let [_, _, _, a, b, c] = LEAVES;
    compare(format!("(all (any {a} {b}) (any {b} {c}))"), &[3, 4, 4, 5]);
    for f in 0..=16 {
        let roster: Vec<_> = (0..3 * f + 1).map(|i| format!("@v{i}")).collect();
        let report = analyse(QUORUM, Some(&roster)).unwrap();
        let CertificationPlan::Quorum {
            validators,
            faults,
            signatures,
            needs_roster: false,
        } = report.acts["pay"].resources[0].certification
        else {
            panic!("unresolved committee")
        };
        assert_eq!(
            format!("{validators}|{faults}|{signatures}"),
            expected.next().unwrap()
        );
    }
    for rights in 0..9 {
        for left in 0..10 {
            for right in 0..10 {
                assert_eq!(
                    safe_split(rights, left, right).to_string(),
                    expected.next().unwrap()
                );
            }
        }
    }
    // Also compare the actual three-valued witness evaluator with the
    // support table. An absent referenced snapshot supplies Unknown.
    use cbcl_core::store::ContentHash;
    use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
    use cbcl_witness::{self as witness, Verdict};
    let msg = parse_message(
        &parse(
            "(signed @alice (lang records (publish @bob :witness () :thread t :caused-by begin)))",
        )
        .unwrap(),
    )
    .unwrap();
    let choices = [LEAVES[0], LEAVES[1], LEAVES[3]];
    for a in choices {
        for b in choices {
            for c in choices {
                for left in ["all", "any"] {
                    for right in ["all", "any"] {
                        for expr in [
                            format!("({left} ({right} {a} {b}) {c})"),
                            format!("({left} {a} ({right} {b} {c}))"),
                        ] {
                            let reg = parse_and_install_dialect(&parse(&fixture(&expr)).unwrap())
                                .unwrap();
                            let observed = witness::verify(
                                reg.get(1).unwrap(),
                                &msg,
                                &Default::default(),
                                &ContentHash(String::new()),
                                &Default::default(),
                                &witness::NoProfiles,
                            );
                            let p = plan(&expr);
                            let from_table = p
                                .alternatives
                                .iter()
                                .map(|row| {
                                    row.iter()
                                        .map(|&i| match p.atoms[i] {
                                            Input::Snapshot { .. } => Verdict::Unknown,
                                            _ => Verdict::Valid,
                                        })
                                        .min()
                                        .unwrap_or(Verdict::Valid)
                                })
                                .max()
                                .unwrap_or(Verdict::Invalid);
                            assert_eq!(from_table, observed, "{expr}");
                            assert_eq!(format!("{observed:?}"), expected.next().unwrap(), "{expr}");
                        }
                    }
                }
            }
        }
    }
    // Check first-All selection, pooled names and literal begin. Compare
    // every inventory of the six predecessor types to Lean's justified.
    let clauses = [
        "begin",
        "aa",
        "(any aa bb)",
        "(all aa bb)",
        "(all aa bb cc)",
    ];
    for first in clauses {
        for second in ["dd", "ee", "(any dd ee)", "(all dd ee)", "(all dd ee ff)"] {
            let text = format!(
                "(define flow (cbcl) @host
              (extend aa (to) (tell to)) (extend bb (to) (tell to))
              (extend cc (to) (tell to)) (extend finish (to) (tell to))
              (extend dd (to) (tell to)) (extend ee (to) (tell to)) (extend ff (to) (tell to))
              (protocol (then begin aa) (then begin bb) (then begin cc)
                 (then begin dd) (then begin ee) (then begin ff)
                 (then {first} finish) (then {second} finish)))"
            );
            let report = analyse(&text, None).unwrap();
            let step = &report.acts["finish"].predecessors["finish"];
            for mask in 0..64 {
                let seen = |s: &String| {
                    let i = ["aa", "bb", "cc", "dd", "ee", "ff"]
                        .iter()
                        .position(|t| t == s)
                        .unwrap();
                    mask & (1 << i) != 0
                };
                let enabled = step.alternatives.iter().any(|r| r.iter().all(seen));
                assert_eq!(
                    format!("{}|{enabled}", step.minimum_types.unwrap()),
                    expected.next().unwrap(),
                    "{first} {second} {mask}"
                );
            }
        }
    }
    assert_eq!(expected.next(), None);
}
