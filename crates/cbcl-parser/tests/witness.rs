//! Authentication here is a fixture. The VC adapter separately exercises
//! genuine issuer and holder signatures.
use cbcl_core::{
    admission::{AdmissionGate, AdmissionState},
    canonical::dialect_hash,
    dialect::Dialect,
    message::Message,
    role::{parse_wrapper_cast, Endpoint},
    sexpr::SExpr,
    state::{wire_address, Act},
    store::ContentHash,
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_dialect, parse_message};
use cbcl_witness::AdmissionMonitor;
use cbcl_witness::{self as witness, Profiles, Verdict::*};

mod witness_fixture;
use witness_fixture::FIXTURE_PIN;

const PREFIX: &str = "(define peer-review (cbcl) @author
  (roles (author (* reviewer)))
  (extend submit (doc) :from author :to reviewer (tell @reviewer doc))
  (extend review (result) :from reviewer :to author (tell @author result))
  (protocol (then begin submit review))";
const VALID: &str = r#"((@a :org "Sydney") (@b :org "Melbourne") (@c :org "ANU"))"#;
const POLICY: &str = "(witness cast
    (all (= (count (role reviewer)) 2)
         (distinct p cast (key p))
         (every p cast (member (field p :org) universities))
         (distinct p cast (field p :org))))";

fn install(s: &str) -> Dialect {
    parse_and_install_dialect(&parse(s).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}
fn dialect(clauses: &str) -> Dialect {
    install(&format!("{PREFIX} {clauses})"))
}
fn msg(s: &str) -> Message {
    parse_message(&parse(s).unwrap()).unwrap()
}
fn root(d: &Dialect, fields: &str) -> Message {
    msg(&format!(
        r#"(with-roles ((author @a) (reviewer @b @c))
       :dialect "{}" {fields} (signed @a "sig" (hello :thread "t" :caused-by begin)))"#,
        dialect_hash(d)
    ))
}
struct Gate;
impl AdmissionGate for Gate {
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
fn result(d: &Dialect, fields: &str) -> AdmissionState {
    AdmissionMonitor::new(d.clone(), endpoint(), root(d, fields), Gate)
        .unwrap()
        .step()
        .unwrap()
        .state
}

#[test]
fn role_alias_and_signed_policy() {
    let old = install(&format!("{})", PREFIX.replace("(roles", "(:roles")));
    let plain = dialect("");
    assert_eq!(plain, old);
    let d = dialect("(set universities @anu) (witness cast (member @anu universities))");
    assert_ne!(plain.hash, d.hash);
    assert_ne!(
        d.hash,
        dialect("(set universities @anu @sydney) (witness cast (member @anu universities))").hash
    );
    assert_ne!(
        d.hash,
        dialect("(set universities @anu) (witness cast (member @sydney universities))").hash
    );
    assert_eq!(result(&d, ":witness ()"), AdmissionState::Accepted);
}

#[test]
fn invalid_syntax_is_rejected_before_admission() {
    for clauses in [
        "(:roles (a))",
        "(set s a a)",
        &format!("(predicate p (x x) (lang fixture (semantics \"{FIXTURE_PIN}\" 5000000))) (witness cast (= 1 1))"),
        "(witness missing (= 1 1))",
        "(witness cast (any (= 1 1) (broken)))",
        "(witness (act missing) (= 1 1))",
        "(witness cast (every p (role missing) (= 1 1)))",
        "(witness cast (any (= 1 1) (verify unknown)))",
        "(witness cast (all (= 1 1)))",
        "(witness cast (distinct p cast (key q)))",
        "(witness cast (member x missing))",
        "(witness cast (= 1 1)) (witness cast (= 1 1))",
        &format!("(predicate p (x) (lang fixture (semantics \"{FIXTURE_PIN}\" 5000000))) (witness cast (verify p))"),
        "(witness cast (every sender cast (= 1 1)))",
        "(set a (snapshot \"bad\")) (witness cast (= 1 1))",
    ] {
        assert!(
            parse_dialect(&parse(&format!("{PREFIX} {clauses})")).unwrap()).is_err(),
            "{clauses}"
        );
    }
}

#[test]
fn cast_obligation_blocks_unknown_duplicate_or_absent_claims() {
    let d = dialect(&format!(
        r#"(set universities "Sydney" "Melbourne" "ANU") {POLICY}"#
    ));
    assert_eq!(
        result(&d, &format!(":witness {VALID}")),
        AdmissionState::Accepted
    );
    for text in [
        String::new(),
        ":witness ()".into(),
        format!(":witness {}", VALID.replace("ANU", "Sydney")),
        format!(":witness {}", VALID.replace("ANU", "Other")),
        format!(":witness {}", VALID.replace("@c", "@b")),
        format!(":witness {}", VALID.replace("@c", "@outsider")),
        format!(":witness {}", VALID.replace("@c", "@c :org @bad")),
    ] {
        assert!(
            matches!(result(&d, &text), AdmissionState::Rejected(_)),
            "{text}"
        );
    }
}

#[test]
fn reference_resolution_and_pending_root_gate_descendants() {
    let rows = parse(VALID).unwrap();
    let pin = witness::address(&rows);
    let d = dialect(&format!(
        r#"(set universities "Sydney" "Melbourne" "ANU") {POLICY}"#
    ));
    let r = root(&d, &format!(":witness (ref \"{pin}\")"));
    let mut m = AdmissionMonitor::new(d, endpoint(), r, Gate).unwrap();
    let child = msg(&format!(
        r#"(signed @a (lang peer-review
        (submit (@b @c) "doc" :thread "t" :caused-by "{}")))"#,
        m.root().0
    ));
    let hash = m.receive(child).unwrap();
    assert!(m.drain_ready().is_empty());
    let report = m.explain_witness(m.root()).unwrap();
    assert_eq!(
        report.missing().cloned().collect::<Vec<_>>(),
        [witness::Dependency::Evidence(pin.clone())]
    );
    assert!(m.provide_evidence(&pin, parse("wrong").unwrap()).is_err());
    assert!(m.drain_ready().is_empty());
    m.provide_evidence(&pin, rows).unwrap();
    let ready = m.explain_witness(m.root()).unwrap();
    assert_eq!(ready.verdict, Valid);
    assert_eq!(ready.missing().count(), 0);
    assert_eq!(m.state(m.root()), Some(&AdmissionState::Pending));
    assert_eq!(m.drain_ready().len(), 2);
    assert_eq!(m.state(&hash), Some(&AdmissionState::Accepted));
}

#[test]
fn replay_verdict_table_with_missing_snapshot() {
    let absent = witness::address(&parse("missing").unwrap());
    for op in ["all", "any"] {
        for (a, x) in [
            ("(= 1 1)", Valid),
            ("(= 1 2)", Invalid),
            ("(member @a missing)", Unknown),
        ] {
            for (b, y) in [
                ("(= 1 1)", Valid),
                ("(= 1 2)", Invalid),
                ("(member @a missing)", Unknown),
            ] {
                let d = dialect(&format!(
                    "(set missing (snapshot \"{absent}\")) (witness cast ({op} {a} {b}))"
                ));
                let v = match result(&d, ":witness ()") {
                    AdmissionState::Pending => Unknown,
                    AdmissionState::Accepted => Valid,
                    _ => Invalid,
                };
                assert_eq!(v, if op == "all" { x.min(y) } else { x.max(y) });
                let monitor =
                    AdmissionMonitor::new(d.clone(), endpoint(), root(&d, ":witness ()"), Gate)
                        .unwrap();
                let report = monitor.explain_witness(monitor.root()).unwrap();
                assert_eq!(report.verdict, v, "{report}");
                assert_eq!(report.explanation.is_empty(), v == Valid);
                assert_eq!(
                    report.missing().count(),
                    usize::from(v == Unknown),
                    "{report}"
                );
            }
        }
    }
}

struct Fixture(&'static str);

impl Profiles for Fixture {
    fn language(&self, name: &str, _: &str, _: witness::Phase) -> Option<&witness::LanguageModule> {
        (name == self.0).then(witness_fixture::module)
    }
}

#[test]
fn act_challenge_binds_payload_thread_and_root_but_excludes_evidence() {
    let d = dialect(&format!(
        r#"
        (witness submit (receipt (context act signer)))
        (predicate receipt (key) (lang fixture :pin "{FIXTURE_PIN}" :fuel 5000000))"#
    ));
    let canonical = dialect(&format!(
        r#"
        (witness (act submit) (verify receipt sender))
        (predicate receipt (key) (lang fixture (semantics "{FIXTURE_PIN}" 5000000)))"#
    ));
    assert_eq!(d.hash, canonical.hash);
    assert_eq!(d.witnesses, canonical.witnesses);
    let r = root(&d, "");
    let Message::Wrapped { params, .. } = &r else {
        panic!()
    };
    let cast = parse_wrapper_cast(params, &d.roles).unwrap();
    let mut m = AdmissionMonitor::with_profiles(d.clone(), endpoint(), r, Gate, Fixture("fixture"))
        .unwrap();
    let id = m.root().clone();
    let make = |doc: &str, fields: &str| {
        msg(&format!(
            r#"(signed @a (lang peer-review
        (submit (@b @c) "{doc}" :thread "t" :caused-by "{}" {fields})))"#,
            id.0
        ))
    };
    let challenge = witness::statement(&d, &make("doc", ""), &id, witness::Scope::Act).unwrap();
    assert_eq!(
        challenge,
        witness::statement(&canonical, &make("doc", ""), &id, witness::Scope::Act).unwrap()
    );
    let fields = format!(r#":witness ((@a :receipt (inline "{challenge}")))"#);
    let good = make("doc", &fields);
    for wrong in [":fixture", ":evidence", ":someone-else"] {
        let misdirected = make("doc", &fields.replace(":receipt", wrong));
        assert_eq!(
            witness::verify(
                &d,
                &misdirected,
                &cast,
                &id,
                &Default::default(),
                &Fixture("fixture")
            ),
            Invalid
        );
    }
    assert_eq!(
        witness::verify(
            &d,
            &good,
            &cast,
            &id,
            &Default::default(),
            &witness::NoProfiles
        ),
        Unknown
    );
    assert_eq!(
        witness::verify(
            &d,
            &good,
            &cast,
            &ContentHash("other".into()),
            &Default::default(),
            &Fixture("fixture")
        ),
        Invalid
    );
    let accepted = m.receive(good).unwrap();
    let rejected = m.receive(make("other", &fields)).unwrap();
    let missing = m.receive(make("doc", "")).unwrap();
    m.drain_ready();
    assert_eq!(m.state(&accepted), Some(&AdmissionState::Accepted));
    for hash in [rejected, missing] {
        assert!(matches!(m.state(&hash), Some(AdmissionState::Rejected(_))));
    }
}

#[test]
fn frozen_governance_set_is_replayable() {
    let source = install(
        "(define registry (cbcl) @council
       (extend begin-round (to) (tell to)) (extend accredit (to org) (tell to :org org))
       (shape accredit (require :org string))
       (protocol (then begin begin-round accredit))
       (state (universities (values accredit :org))))",
    );
    let mut acts = vec![Act::from_message(
        msg("(lang registry (begin-round @room :thread season :caused-by begin))"),
        "@council",
    )
    .unwrap()];
    let start = acts[0].address.clone();
    let accredit = |name: &str| {
        Act::from_message(msg(&format!("(lang registry (accredit @room :thread season :caused-by {start} :replaces () :org \"{name}\"))")),"@council").unwrap()
    };
    for org in ["Sydney", "ANU", "Melbourne"] {
        acts.push(accredit(org));
    }
    for (i, act) in acts.iter().enumerate() {
        assert_eq!(
            cbcl_parser::state_exports::admit(
                &source,
                &cbcl_core::store::ThreadId("season".into()),
                &acts[..i],
                act
            ),
            cbcl_parser::state_exports::Admission::Accepted
        );
    }
    assert!(witness::state_snapshot(&source, "season", &acts[1..], "universities").is_err());
    assert!(witness::state_snapshot(&source, "other", &acts, "universities").is_err());
    let snapshot =
        |acts: &[Act]| witness::state_snapshot(&source, "season", acts, "universities").unwrap();
    let object = snapshot(&acts);
    let pin = object.pin().to_owned();
    let d = dialect(&format!("(set universities (snapshot \"{pin}\")) {POLICY}"));
    let r = root(&d, &format!(":witness {VALID}"));
    let mut m = AdmissionMonitor::new(d, endpoint(), r, Gate).unwrap();
    assert_eq!(m.step().unwrap().state, AdmissionState::Pending);
    acts.reverse();
    assert_eq!(object, snapshot(&acts));
    acts.push(accredit("Other"));
    assert!(m.provide_snapshot(&pin, snapshot(&acts)).is_err());
    m.provide_snapshot(&pin, object).unwrap();
    assert_eq!(m.step().unwrap().state, AdmissionState::Accepted);
}

#[test]
fn from_is_checked_by_cbcl_before_language_dispatch() {
    let source = dialect_hash(&dialect(""));
    for invalid in [
        "(from)",
        "(from names)",
        "(from names x y)",
        "(from names :bad)",
        "(from names ?sender)",
        "(from missing x)",
        "(from names x) (from names x)",
        "(from (snapshot names) x)",
        "(from (thread registry names (at (content :cut))) x)",
        "(from (thread registry names (at (content :thread))) x)",
        "(from (thread missing names (at (content :cut))) x)",
    ] {
        let src = format!(
            "{PREFIX} (threads (registry {source})) (theory local (lang custom (semantics \"{FIXTURE_PIN}\" 5000000) {invalid}))
            (set names @a) (witness cast (any (= 1 1) (verify local (ok)))))"
        );
        assert!(
            parse_and_install_dialect(&parse(&src).unwrap()).is_err(),
            "{invalid}"
        );
    }
    // Even a completely unused language cannot hide an unbound source.
    let bad = format!("{PREFIX} (theory local (lang custom (semantics \"{FIXTURE_PIN}\" 5000000) (from missing x))) (witness cast (= 1 1)))");
    assert!(parse_and_install_dialect(&parse(&bad).unwrap()).is_err());
    // Forward references are legal and each block has its own local names.
    let named = |source: &str| {
        dialect(&format!(
            r#"(theory first (lang a (semantics "{FIXTURE_PIN}" 5000000) (from {source} x)))
           (theory second (lang b (semantics "{FIXTURE_PIN}" 5000000) (from people x)))
           (set names @a) (set people @b)
           (witness cast (any (verify first (ok)) (verify second (ok))))"#
        ))
    };
    let d = named("names");
    assert_eq!(result(&d, ":witness ()"), AdmissionState::Pending);
    let changed = named("people");
    assert_ne!(dialect_hash(&d), dialect_hash(&changed));
}

#[test]
fn snapshot_membership_and_language_inputs_preserve_the_source_type() {
    for (ty, who) in [("agent-key", "@a"), ("string", "\"@a\"")] {
        let source = install(&format!(
            "(define registry (cbcl) @bank (extend issue (to who) (tell to :who who))
             (shape issue (require :who {ty})) (protocol (then begin issue))
             (state (entries (set-union issue :who))))"
        ));
        let row = Act::from_message(
            msg(&format!(
                "(lang registry (issue @room :who {who} :thread t :caused-by begin))"
            )),
            "@bank",
        )
        .unwrap();
        for (policy, expected) in [
            ("(witness cast (member @a entries))", ty == "agent-key"),
            ("(witness cast (member \"@a\" entries))", ty == "string"),
            (
                &format!(
                    r#"(theory names-policy (lang text (semantics "{FIXTURE_PIN}" 5000000) (from entries names)))
                       (witness cast (verify names-policy (contains name)))"#
                ),
                ty == "string",
            ),
        ] {
            let cut = witness::state_snapshot(&source, "t", std::slice::from_ref(&row), "entries")
                .unwrap();
            let pin = cut.pin().to_owned();
            let d = dialect(&format!("(set entries (snapshot \"{pin}\")) {policy}"));
            let r = root(&d, ":witness ()");
            let mut m =
                AdmissionMonitor::with_profiles(d, endpoint(), r, Gate, Fixture("text")).unwrap();
            assert_eq!(m.step().unwrap().state, AdmissionState::Pending);
            m.provide_snapshot(&pin, cut).unwrap();
            let state = m.step().unwrap().state;
            if expected {
                assert_eq!(state, AdmissionState::Accepted);
            } else {
                assert!(matches!(state, AdmissionState::Rejected(_)));
            }
        }
    }
}

#[test]
fn contextual_pipelines_do_not_skip_witnesses() {
    use cbcl_core::{
        agent::{Agent, AgentOutcome},
        store::ThreadedMessageStore,
    };
    use cbcl_parser::pipeline::{run_pipeline_full, PipelineContext, PipelineResult};
    let d = dialect("(witness cast (= 1 1))");
    let message = root(&d, "");
    let registry =
        parse_and_install_dialect(&parse(&format!("{PREFIX} (witness cast (= 1 1)))")).unwrap())
            .unwrap();
    let store = ThreadedMessageStore::new();
    let ctx = PipelineContext::new(&registry, &store);
    let encoded = cbcl_core::serializer::serialize(&SExpr::from(&message));
    assert!(matches!(
        run_pipeline_full(&encoded, &ctx),
        PipelineResult::ValidationError(_)
    ));
    let mut agent = Agent::new("@a");
    agent.install_dialect(d).unwrap();
    assert!(matches!(
        agent.evaluate_and_apply(&message),
        AgentOutcome::CausalReject(_)
    ));
    assert!(agent.thread("t").is_none());
}

#[test]
fn role_free_act_requires_evidence_and_matching_authenticated_identity() {
    use cbcl_core::store::ThreadId;
    use cbcl_parser::state_exports::{admit, Admission};
    let d = install(
        "(define ledger (cbcl) @a
        (extend open (to) (tell to))
        (protocol (then begin open))
        (set allowed @a @b)
        (witness (act open) (member sender allowed)))",
    );
    let trial = |key: &str, signer: &str, attachment: &str| {
        let act = Act::from_message(
            msg(&format!(
                "(signed {key} (lang ledger (open @bob :thread t :caused-by begin {attachment})))"
            )),
            signer,
        )
        .unwrap();
        admit(&d, &ThreadId("t".into()), &[], &act)
    };
    assert_eq!(trial("@a", "@a", ":witness ()"), Admission::Accepted);
    for result in [
        trial("@a", "@b", ":witness ()"),
        trial("@a", "@a", ""),
        trial("@c", "@c", ":witness ()"),
    ] {
        assert!(matches!(result, Admission::Rejected(_)), "{result:?}");
    }
}

#[test]
fn commitments_bind_witness_but_proposal_excludes_it() {
    let d = dialect("(witness cast (distinct p cast (key p)))");
    let first = root(&d, ":witness ()");
    let other = root(&d, ":witness ((@a :extra 1))");
    assert_ne!(wire_address(&first), wire_address(&other));
    let challenge = |m: &Message| {
        witness::statement(&d, m, &ContentHash(String::new()), witness::Scope::Cast).unwrap()
    };
    assert_eq!(challenge(&first), challenge(&other));
    let changed = cbcl_core::serializer::serialize(&SExpr::from(&first));
    for variant in [
        changed.replace("@b", "@d"),
        changed.replace("\"t\"", "\"different\""),
    ] {
        assert_ne!(challenge(&first), challenge(&msg(&variant)));
    }
    assert_ne!(
        challenge(&first),
        witness::statement(&d, &first, &ContentHash(String::new()), witness::Scope::Act).unwrap()
    );
}

#[test]
fn branches_and_programmatic_declarations_are_bounded() {
    let mut expr = "(= 1 1)".to_string();
    for i in 0..12 {
        expr = format!("(every p{i} cast {expr})");
    }
    // A cheap success cannot conceal a scope-wide budget failure.
    for rule in [
        expr.clone(),
        format!("(any (= 1 1) {expr})"),
        format!("(any {expr} (= 1 1))"),
    ] {
        let d = dialect(&format!("(witness cast {rule})"));
        assert!(matches!(
            result(&d, ":witness ()"),
            AdmissionState::Rejected(_)
        ));
        let m =
            AdmissionMonitor::new(d.clone(), endpoint(), root(&d, ":witness ()"), Gate).unwrap();
        let report = m.explain_witness(m.root()).unwrap();
        assert_eq!(report.verdict, Invalid);
        assert_eq!(report.explanation[0].reason, witness::Reason::ScopeBudget);
    }
    let mut d = dialect("(witness cast (= 1 1))");
    d.witnesses.push(parse("(witness cast (= 1 1))").unwrap());
    assert!(cbcl_core::dialect::DialectRegistry::new()
        .install(d)
        .is_err());
}

#[test]
fn content_selectors_require_act_scope_and_application_keys() {
    for clause in [
        "(witness cast (= (content :program) sum))",
        "(witness cast (every p cast (= (content) (key p))))",
        "(witness (act submit) (= (content program) sum))",
        "(witness (act submit) (= (content :program :input) sum))",
        "(witness (act submit) (= (content :witness) bypass))",
        "(witness (act submit) (= (content :thread) t))",
        "(witness (act submit) (= (content :caused-by) begin))",
        "(witness (act submit) (= (content :sender) @a))",
        "(witness (act submit) (any (= 1 1) (= (content :from) @a)))",
    ] {
        assert!(
            parse_dialect(&parse(&format!("{PREFIX} {clause})")).unwrap()).is_err(),
            "{clause}"
        );
    }
}

#[test]
fn act_selectors_preserve_types_and_separate_signed_content_from_claims() {
    let d = dialect(
        r#"
         (set approved sum max)
         (witness (act submit)
           (all (member (content :program) approved)
                (= (content) (content :input))
                (= (content :output) 9)
                (= (field sender :program) other)))"#,
    );
    let r = root(&d, "");
    let mut m = AdmissionMonitor::new(d, endpoint(), r, Gate).unwrap();
    let id = m.root().0.clone();
    let submit = |fields: &str| {
        msg(&format!(
            r#"(signed @a (lang peer-review
        (submit (@b @c) (4 5) :thread "t" :caused-by "{id}" {fields}
          :witness ((@a :output 9 :program other)))))"#
        ))
    };
    let ok = m
        .receive(submit(":output 9 :program sum :input (4 5)"))
        .unwrap();
    let mut failures = Vec::new();
    for fields in [
        ":program sum :input (4 5)",
        ":program sum :input (4 5) :other :output 9",
        ":program sum :input (4 5) :nested (:output 9)",
        ":program sum :input (4 5) :output \"9\"",
        ":program sum :input (4 \"5\") :output 9",
        ":program \"sum\" :input (4 5) :output 9",
        ":program max :input (5 4) :output 9",
    ] {
        failures.push(m.receive(submit(fields)).unwrap());
    }
    m.drain_ready();
    assert_eq!(m.state(&ok), Some(&AdmissionState::Accepted));
    for id in failures {
        assert!(matches!(
            m.state(&id),
            Some(AdmissionState::Rejected(
                cbcl_core::protocol::CausalViolation::Witness { .. }
            ))
        ));
    }
}

#[test]
fn selection_bounds_and_missing_fields_are_checked_per_alternative() {
    use cbcl_core::store::ThreadId;
    use cbcl_parser::state_exports::{admit, Admission};
    let d = install(
        "(define readings (cbcl) @a
        (extend report (data) (tell @b data))
        (protocol (then begin report))
        (witness (act report)
          (any (= (content :missing) 0) (= (content :data) (content)))))",
    );
    let test = |value: &str| {
        let act = Act::from_message(
            msg(&format!(
                "(signed @a (lang readings
            (report @b {value} :data {value} :witness () :thread t :caused-by begin)))"
            )),
            "@a",
        )
        .unwrap();
        admit(&d, &ThreadId("t".into()), &[], &act)
    };
    let list = |n| format!("({})", "() ".repeat(n));
    let string = |n| format!("\"{}\"", "a".repeat(n));
    for value in [list(255), string(4096)] {
        assert_eq!(test(&value), Admission::Accepted);
    }
    for value in [list(256), string(4097)] {
        assert!(matches!(test(&value), Admission::Rejected(_)));
    }
}

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn raw_syntax_agrees_with_lean() {
    let run = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessSyntaxOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{} {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let cases = String::from_utf8(run.stdout).unwrap();
    let d = dialect("(witness cast (= 1 1))");
    let mint_policy = format!(
        r#"(theory mint-policy (lang spindle (semantics "{FIXTURE_PIN}" 5000000) (given ok)))"#
    );
    let mut accepted = 0;
    for line in cases.lines() {
        let mut items = line.split('\t');
        let kind = items.next().unwrap();
        let expected = items.next().unwrap().parse::<bool>().unwrap();
        let input = items.next().unwrap();
        assert!(items.next().is_none());
        let got = match kind {
            "declaration" => {
                let structural =
                    parse(input).is_ok_and(|x| witness::check_source_syntax(&[x]).is_ok());
                assert_eq!(structural, expected, "syntax: {line}");
                let extra = if input.starts_with("(witness") {
                    ""
                } else {
                    "(witness cast (= 1 1))"
                };
                let language = if input.starts_with("(witness") && input.contains("mint-policy ") {
                    mint_policy.as_str()
                } else {
                    ""
                };
                let source = format!(
                    "{PREFIX} {language} (set accepted 9) (predicate valid (x y) (lang fixture (semantics \"{FIXTURE_PIN}\" 5000000))) {input} {extra})"
                );
                parse(&source).is_ok_and(|tree| parse_dialect(&tree).is_ok())
            }
            "evidence" => result(&d, &format!(":witness {input}")) == AdmissionState::Accepted,
            _ => panic!("unknown fixture {kind}"),
        };
        assert_eq!(got, expected, "{line}");
        accepted += usize::from(got);
    }
    assert_eq!(cases.lines().count(), 147);
    assert!(accepted > 0 && accepted < cases.lines().count());
}

#[test]
fn report_limit_preserves_a_decisive_dependency() {
    let pin = witness::address(&parse("fixture").unwrap());
    let failures = "(= 1 2) ".repeat(129);
    for (extra, verdict, count, truncated) in [
        ("(= 2 1)", Invalid, 128, true),
        ("(member @a missing)", Unknown, 1, false),
        ("(= 1 1)", Valid, 0, false),
    ] {
        let d = dialect(&format!(
            r#"(set missing (snapshot "{pin}")) (witness cast (any {failures} {extra}))"#
        ));
        let m =
            AdmissionMonitor::new(d.clone(), endpoint(), root(&d, ":witness ()"), Gate).unwrap();
        let report = m.explain_witness(m.root()).unwrap();
        assert_eq!(report.verdict, verdict);
        assert_eq!(report.explanation.len(), count);
        assert_eq!(report.truncated, truncated);
        assert_eq!(report.missing().count(), usize::from(verdict == Unknown));
    }
}

#[test]
fn source_calls_preserve_signed_inputs_and_opaque_language_data() {
    use cbcl_core::canonical::dialect_canonical_bytes;
    let head = format!(r#":pin "{FIXTURE_PIN}" :fuel 5000000"#);
    let legacy = format!(r#"(semantics "{FIXTURE_PIN}" 5000000)"#);
    let registry = dialect_hash(&dialect(""));
    // Both goal and adapter data deliberately resemble CBCL selectors.
    let data = "(given (receipt :doc (context act signer)))";
    let goal = "(receipt ?sender :doc (context act signer))";
    let source = dialect(&format!(
        r#"
        (threads (registry {registry}))
        (witness submit
          (all (every p cast (receipt (key p) :doc))
               (distinct p cast (field p :org))
               (status {goal})))
        (predicate receipt (key doc) (lang fixture {head}))
        (theory status (lang policy {head}
          (from (thread registry people (at :cut)) approved) {data}))"#
    ));
    let signed = dialect(&format!(
        r#"
        (threads (registry {registry}))
        (witness (act submit)
          (all (every p cast (verify receipt (key p) (content :doc)))
               (distinct p cast (field p :org))
               (verify status {goal})))
        (predicate receipt (key doc) (lang fixture {legacy}))
        (theory status (lang policy {legacy}
          (from (thread registry people (at (content :cut))) approved) {data}))"#
    ));
    assert_eq!(source.witnesses, signed.witnesses);
    assert_eq!(
        dialect_canonical_bytes(&source),
        dialect_canonical_bytes(&signed)
    );
    assert_eq!(source.hash, signed.hash);
    let plan = |d| witness::coordination::analyse(d, None).unwrap();
    assert_eq!(plan(&source), plan(&signed));
}

#[test]
fn source_checks_scope_arity_headers_and_reserved_names() {
    let lang = format!(r#"(lang fixture :pin "{FIXTURE_PIN}" :fuel 5000000)"#);
    let invalid = |body: &str| {
        let src = format!("{PREFIX} {body})");
        assert!(parse_dialect(&parse(&src).unwrap()).is_err(), "{body}");
    };
    for name in ["all", "any", "member", "context", "verify", "literal"] {
        invalid(&format!(
            "(predicate {name} () {lang}) (witness cast (= 1 1))"
        ));
    }
    for form in [
        "(witness submit (receipt))",
        "(witness submit (receipt :doc :other))",
        "(witness submit (verify receipt :doc))",
        "(witness submit (missing :doc))",
        "(witness cast (receipt :doc))",
        "(witness cast (= :doc :doc))",
        "(witness cast (receipt (context act content)))",
        "(witness submit (receipt (context act sender)))",
        "(witness submit (receipt (context observation frontier)))",
        "(witness submit (= :doc 1)) (witness (act submit) (= 1 1))",
    ] {
        invalid(&format!("(predicate receipt (x) {lang}) {form}"));
    }
    for key in ["witness", "sender", "thread", "caused-by", "from", "to"] {
        invalid(&format!("(witness submit (any (= 1 1) (= :{key} 0)))"));
    }
    for header in [
        r#":fuel 5 :pin "PIN""#,
        r#":pin "PIN" :fuel 0"#,
        r#":pin "PIN" :fuel 20000001"#,
        r#":pin "PIN" :fuel 5 :fuel 6"#,
        r#":pin "PIN" :cost 5"#,
        r#":pin "PIN" :fuel 5 (semantics "PIN" 5)"#,
    ] {
        invalid(
            &format!("(theory test (lang fixture {header})) (witness submit (test (ok)))")
                .replace("PIN", FIXTURE_PIN),
        );
    }
}

fn check_keyword_selectors(k: &str, visible: bool, cut: bool, slot: bool) {
    let registry = dialect_hash(&dialect(""));
    let lang = format!(r#":pin "{FIXTURE_PIN}" :fuel 5000000"#);
    let check = |clauses: String, expected| {
        let result = parse_dialect(&parse(&format!("{PREFIX} {clauses})")).unwrap());
        assert_eq!(result.is_ok(), expected, "{clauses} {:?}", result.err());
    };
    check(format!("(witness submit (= :{k} 1))"), visible);
    check(
        format!("(witness (act submit) (= (content :{k}) 1))"),
        visible,
    );
    check(
        format!("(witness cast (every p cast (= (field p :{k}) 1)))"),
        visible,
    );
    check(
        format!("(witness submit (= (literal :{k}) (literal :{k})))"),
        true,
    );
    check(
        format!(
            "(predicate permit (x) (lang demo {lang}))
        (witness submit (any (= 1 1) (permit :{k})))"
        ),
        visible,
    );
    check(
        format!(
            "(theory access (lang demo {lang}))
        (witness submit (access (ok ?{k})))"
        ),
        slot,
    );
    for pin in [format!(":{k}"), format!("(content :{k})")] {
        check(
            format!(
                "(threads (registry {registry}))
            (theory access (lang demo {lang} (from (thread registry people (at {pin})) approved)))
            (witness submit (access (ok)))"
            ),
            cut,
        );
    }
}

#[test]
fn witnesses_can_only_select_application_fields() {
    use cbcl_core::keyword::{BOOKKEEPING_KEYWORDS, ROUTING_KEYWORDS};
    for k in ROUTING_KEYWORDS
        .iter()
        .chain(BOOKKEEPING_KEYWORDS)
        .chain(&["signer", "witness"])
    {
        check_keyword_selectors(k, false, false, *k == "sender");
    }
    for k in [
        "amount",
        "escrow-next",
        "replaces-id",
        "claimed-signer",
        "pin",
        "fuel",
    ] {
        check_keyword_selectors(k, true, true, true);
    }
    let d = dialect("(witness cast (= (context act signer) @a))");
    assert_eq!(
        result(&d, ":witness ((@a :label :signer))"),
        AdmissionState::Accepted
    );
    assert!(matches!(
        result(&d, ":witness ((@a :signer @b))"),
        AdmissionState::Rejected(_)
    ));
}

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn keyword_boundaries_agree_with_lean() {
    use cbcl_core::keyword;
    let run = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "KeywordOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let cases = String::from_utf8(run.stdout).unwrap();
    assert!(
        run.status.success(),
        "{cases}{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let mut seen = std::collections::BTreeSet::new();
    for row in cases.lines() {
        let cols: Vec<_> = row.split('\t').collect();
        let &[k, class, plain, guarded, act, accepted, literal, allowed, visible, lowered, cut, slot] =
            cols.as_slice()
        else {
            panic!("unexpected Lean output {row}")
        };
        assert!(seen.insert(k));
        assert_eq!(format!("{:?}", keyword::classify(k)), class, "{k}");
        assert_eq!(keyword::author_field(k, false).to_string(), plain, "{k}");
        assert_eq!(keyword::author_field(k, true).to_string(), guarded, "{k}");
        for (input, ok) in [(act, accepted), (literal, allowed)] {
            assert_eq!(
                parse_message(&parse(input).unwrap()).is_ok().to_string(),
                ok,
                "{input}"
            );
        }
        assert_eq!(keyword::application_field(k).to_string(), visible, "{k}");
        assert_eq!(visible, lowered, "{k}");
        check_keyword_selectors(
            k,
            visible.parse().unwrap(),
            cut.parse().unwrap(),
            slot.parse().unwrap(),
        );
    }
    for k in keyword::ROUTING_KEYWORDS
        .iter()
        .chain(keyword::BOOKKEEPING_KEYWORDS)
        .chain(&["signer", "witness", "amount", "pin", "fuel"])
    {
        assert!(seen.contains(k), "missing Lean case {k}");
    }
}
