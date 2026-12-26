//! Authentication here is a fixture. The VC adapter separately exercises
//! genuine issuer and holder signatures.
use cbcl_core::witness::{self, Scope, Verdict};
use cbcl_core::{
    canonical::dialect_hash, dialect::Dialect, message::Message, sexpr::SExpr, store::ContentHash,
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_dialect, parse_message};

mod witness_fixture;
use witness_fixture::FIXTURE_PIN;

const PREFIX: &str = "(define peer-review (cbcl) @author
  (roles (author (* reviewer)))
  (extend submit (doc) :from author :to reviewer (tell @reviewer doc))
  (extend review (result) :from reviewer :to author (tell @author result))
  (protocol (then begin submit review))";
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

fn rule() -> String {
    format!(r#"(witness cast (lang fixture :pin "{FIXTURE_PIN}" (arbitrary (:input 3))))"#)
}

#[test]
fn opaque_policy_and_role_alias_are_signed() {
    let d = dialect(&rule());
    let alias = install(&format!(
        "{} {})",
        PREFIX.replace("(roles", "(:roles"),
        rule()
    ));
    assert_eq!(dialect_hash(&d), dialect_hash(&alias));
    assert_ne!(
        dialect_hash(&d),
        dialect_hash(&dialect(&rule().replace("3)", "4)")))
    );
    let call = witness::obligations(&d).unwrap()[&None]
        .leaves()
        .next()
        .unwrap();
    assert_eq!(call.policy, &[parse("(arbitrary (:input 3))").unwrap()]);
    assert_eq!(call.pin, FIXTURE_PIN);
    assert_eq!(call.language, "fixture");
    let plain = dialect("");
    assert!(witness::obligations(&plain).unwrap().is_empty());
    assert_ne!(dialect_hash(&d), dialect_hash(&plain));
}

#[test]
fn only_one_expression_per_declared_target() {
    let r = rule();
    for clause in [
        format!("{r} {r}"),
        r.replace("cast", "missing"),
        r.replace("cast", "(act review)"),
        r.replace(FIXTURE_PIN, "bad"),
        r.replace(":pin", ":fuel"),
        r.replace("lang", "all"),
        "(predicate foo () (lang bar))".into(),
        "(theory foo bar)".into(),
        "(threads (x y))".into(),
        "(set x 1)".into(),
        "(witness cast (= 1 1))".into(),
        "(witness review (lang check))".into(),
    ] {
        assert!(
            parse_dialect(&parse(&format!("{PREFIX} {clause})")).unwrap()).is_err(),
            "{clause}"
        );
    }
    let mut d = dialect(&r);
    d.witnesses.push(parse("(set x y)").unwrap());
    assert!(witness::obligations(&d).is_err());
}

#[test]
fn direct_cast_proof_binds_nomination_and_excludes_only_the_attachment() {
    let d = dialect(&rule());
    let hash = ContentHash(String::new());
    let proposal = root(&d, "");
    let digest = witness::statement(&d, &proposal, &hash, Scope::Cast).unwrap();
    let msg = root(&d, &format!(r#":witness "{digest}""#));
    assert_eq!(
        witness::statement(&d, &msg, &hash, Scope::Cast).unwrap(),
        digest
    );
    assert_ne!(
        witness::statement(&d, &msg, &hash, Scope::Act).unwrap(),
        digest
    );
    assert_ne!(
        witness::address(&SExpr::from(&proposal)),
        witness::address(&SExpr::from(&msg))
    );
    let cast = cbcl_core::intend::cast_of(&msg, &d).unwrap();
    assert_eq!(
        witness::verify(&d, &msg, &cast, &hash, witness_fixture::module()),
        Verdict::Valid
    );
    assert_eq!(
        witness::verify(&d, &proposal, &cast, &hash, witness_fixture::module()),
        Verdict::Invalid
    );
    let changed = root(&d, ":witness wrong");
    assert_eq!(
        witness::verify(&d, &changed, &cast, &hash, witness_fixture::module()),
        Verdict::Invalid
    );
}
#[test]
fn contextual_pipelines_do_not_skip_witnesses() {
    use cbcl_core::{
        agent::{Agent, AgentOutcome},
        store::ThreadedMessageStore,
    };
    use cbcl_parser::pipeline::{run_pipeline_full, PipelineContext, PipelineResult};
    let d = dialect(&rule());
    let message = root(&d, "");
    let registry =
        parse_and_install_dialect(&parse(&format!("{PREFIX} {})", rule())).unwrap()).unwrap();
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
        let &[k, class, plain, guarded, act, accepted, literal, allowed, visible] = cols.as_slice()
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
    }
}

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn structural_header_agrees_with_lean() {
    let run = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessSyntaxOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let text = String::from_utf8(run.stdout).unwrap();
    assert!(run.status.success(), "{text}");
    assert_eq!(text.lines().count(), 240);
    for row in text.lines() {
        let (expected, clause) = row.split_once('\t').unwrap();
        let actual = parse_dialect(&parse(&format!("{PREFIX} {clause})")).unwrap()).is_ok();
        assert_eq!(actual.to_string(), expected, "{clause}");
    }
}
