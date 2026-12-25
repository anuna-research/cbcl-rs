//! Fixture gate: host signatures are checked before delivery in production.
use cbcl_core::{
    admission::{
        AdmissionGate,
        AdmissionState::{Accepted, Pending, Rejected},
    },
    canonical::dialect_hash,
    dialect::Dialect,
    message::Message,
    role::Endpoint,
    sexpr::SExpr,
    state::{wire_address, Act},
    store::{ContentHash, ThreadId},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_evidence, Admission},
};
use cbcl_witness::AdmissionMonitor;
use cbcl_witness::{self as witness, Evidence, Scope, Verdict};

struct Gate;
impl AdmissionGate for Gate {
    fn authenticate(&self, m: &Message) -> Result<ContentHash, String> {
        Ok(ContentHash(wire_address(m)))
    }
}
fn endpoint() -> Endpoint {
    Endpoint {
        role: "authority".into(),
        occupant: None,
    }
}
fn src(name: &str, clauses: &str) -> String {
    format!(
        "(define {name} (cbcl) @council
      (roles (authority reader))
      (extend publish (to) :from authority :to reader (tell to))
      (protocol (then begin publish)) {clauses})"
    )
}
fn install(name: &str, clauses: &str) -> Dialect {
    parse_and_install_dialect(&parse(&src(name, clauses)).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}
fn msg(s: &str) -> Message {
    parse_message(&parse(s).unwrap()).unwrap()
}
fn bare(d: &Dialect, thread: &str, attachment: &str) -> String {
    format!(
        r#"(with-roles ((authority @a) (reader @b)) :dialect "{}" {attachment}
     (signed @a (hello :thread "{thread}" :caused-by begin)))"#,
        dialect_hash(d)
    )
}
fn root(d: &Dialect, bindings: &str) -> Message {
    let body = bare(d, "r", "");
    if bindings.is_empty() {
        msg(&body)
    } else {
        msg(&format!("(with-threads ({bindings}) {body})"))
    }
}
fn monitor(d: &Dialect, bindings: &str) -> AdmissionMonitor<Gate> {
    AdmissionMonitor::new(d.clone(), endpoint(), root(d, bindings), Gate).unwrap()
}

#[test]
fn declaration_and_seal_are_exact() {
    for clause in [
        "(threads)",
        "(threads x)",
        "(threads (x))",
        "(threads (x a b))",
        "(threads (x \"bad\"))",
    ] {
        assert!(
            parse_and_install_dialect(&parse(&src("test", clause)).unwrap()).is_err(),
            "{clause}"
        );
    }
    let plain = install("consumer", "");
    let d = install(
        "consumer",
        &format!(
            "(threads (registry {}))",
            dialect_hash(&install("registry", ""))
        ),
    );
    assert_ne!(dialect_hash(&plain), dialect_hash(&d));
    assert_ne!(
        dialect_hash(&d),
        dialect_hash(&install(
            "consumer",
            &format!(
                "(threads (registry {}))",
                dialect_hash(&install("other", ""))
            )
        ))
    );
    let pin = dialect_hash(&plain);
    let binding = format!("(registry \"{pin}\")");
    for binding in [
        "",
        "(registry bad)",
        "(x bad)",
        &format!("(x {pin})"),
        &format!("{binding} {binding}"),
        &format!("{binding} (extra {pin})"),
    ] {
        assert!(AdmissionMonitor::new(d.clone(), endpoint(), root(&d, binding), Gate).is_err());
    }
    assert!(
        AdmissionMonitor::new(plain.clone(), endpoint(), root(&plain, &binding), Gate).is_err()
    );
    let m = root(&d, &binding);
    assert_eq!(parse_message(&SExpr::from(&m)).unwrap(), m);
    let nested = msg(&format!("(with-threads ({binding}) {})", SExpr::from(&m)));
    assert!(AdmissionMonitor::new(d.clone(), endpoint(), nested, Gate).is_err());
    let other = root(&d, &format!("(registry \"{}\")", dialect_hash(&d)));
    let identity = |m: &Message| Act::from_message(m.clone(), "@a").unwrap().address;
    assert_eq!(identity(&m), wire_address(&m));
    assert_ne!(identity(&m), identity(&other));
    let statement =
        |m: &Message| witness::statement(&d, m, &ContentHash(String::new()), Scope::Cast).unwrap();
    assert_ne!(statement(&m), statement(&other));
    let mut owner = monitor(&d, &binding);
    assert!(owner.receive(other).is_err());
}

#[test]
fn diamond_replay_and_early_descendant() {
    let bundle = format!(
        "(dialects {} {} {})",
        src("constitution", ""),
        src("registry", "(threads (law constitution))"),
        src(
            "treasury",
            "(threads (registry registry) (law constitution))"
        )
    );
    let compiled = parse_and_install_dialect(&parse(&bundle).unwrap()).unwrap();
    let constitution = compiled.get(1).unwrap();
    let registry = compiled.get(2).unwrap();
    let treasury = compiled.get(3).unwrap().clone();
    let c = monitor(constitution, "");
    let law = c.root().0.clone();
    let r = monitor(registry, &format!("(law {law})"));
    let bindings = format!("(registry {}) (law {law})", r.root().0);
    let mut t = monitor(&treasury, &bindings);
    let post = msg(&format!(
        "(signed @a (lang treasury (publish @b :thread r :caused-by {})))",
        t.root().0
    ));
    let id = t.receive(post.clone()).unwrap();
    assert!(t.drain_ready().is_empty());
    t.provide_thread(r.thread_root().unwrap()).unwrap();
    assert_eq!(t.step().unwrap().state, Pending);
    assert!(t.drain_ready().is_empty());
    t.provide_thread(c.thread_root().unwrap()).unwrap();
    let events = t.drain_ready();
    assert_eq!(events.len(), 2);
    assert_eq!(events[0].hash, *t.root());
    assert_eq!(t.state(&id), Some(&Accepted));
    assert_eq!(t.receive(post.clone()).unwrap(), id);
    assert!(t.drain_ready().is_empty());

    // Stateless replay and the monitor use the same source graph.
    let root = Act::from_message(root(&treasury, &bindings), "@a").unwrap();
    let post = Act::from_message(post, "@a").unwrap();
    let tid = ThreadId("r".into());
    let mut db = Evidence::default();
    let admit = |xs: &[Act], a: &Act, db: &Evidence| {
        admit_with_evidence(&treasury, &tid, xs, a, db, &witness::NoProfiles)
    };
    assert_eq!(admit(&[], &root, &db), Admission::Pending);
    assert_eq!(
        admit(core::slice::from_ref(&root), &post, &db),
        Admission::Pending
    );
    db.insert_thread(c.thread_root().unwrap()).unwrap();
    db.insert_thread(r.thread_root().unwrap()).unwrap();
    assert_eq!(admit(&[], &root, &db), Admission::Accepted);
    assert_eq!(admit(&[root], &post, &db), Admission::Accepted);
}

#[test]
fn source_delivery_cannot_substitute_a_different_dialect_with_the_same_name() {
    let good = install("registry", "");
    let bad = install("registry", "(witness cast (= 1 1))");
    let child = AdmissionMonitor::new(
        bad.clone(),
        endpoint(),
        msg(&bare(&bad, "r", ":witness ()")),
        Gate,
    )
    .unwrap();
    let d = install("top", &format!("(threads (x {}))", dialect_hash(&good)));
    let link = format!("(x {})", child.root().0);
    let mut t = monitor(&d, &link);
    use cbcl_witness::Dependency;
    assert_eq!(
        t.explain_witness(t.root())
            .unwrap()
            .missing()
            .cloned()
            .collect::<Vec<_>>(),
        [Dependency::Thread(child.root().0.clone())]
    );
    assert_eq!(t.step().unwrap().state, Pending);
    t.provide_thread(child.thread_root().unwrap()).unwrap();
    let report = t.explain_witness(t.root()).unwrap();
    assert_eq!(report.verdict, Verdict::Invalid);
    assert_eq!(report.missing().count(), 0);
    assert!(report.to_string().contains("pinned thread dialect"));
    assert!(matches!(t.step().unwrap().state, Rejected(_)));
    let exact = install("top", &format!("(threads (x \"{}\"))", dialect_hash(&bad)));
    let mut t = monitor(&exact, &link);
    t.provide_thread(child.thread_root().unwrap()).unwrap();
    assert_eq!(t.step().unwrap().state, Accepted);
}

#[test]
fn imported_witness_is_replayed_even_if_not_yet_checked_at_source() {
    let d = install("registry", "(witness cast (= 1 2))");
    let source = AdmissionMonitor::new(
        d.clone(),
        endpoint(),
        msg(&bare(&d, "r", ":witness ()")),
        Gate,
    )
    .unwrap();
    let mut consumer = monitor(
        &install("consumer", &format!("(threads (x {}))", dialect_hash(&d))),
        &format!("(x {})", source.root().0),
    );
    consumer
        .provide_thread(source.thread_root().unwrap())
        .unwrap();
    assert!(matches!(consumer.step().unwrap().state, Rejected(_)));
}

#[test]
fn verifier_sees_only_declared_aliases() {
    use cbcl_witness::threads::BoundThreads;
    let law = install("law", "");
    let source = monitor(&law, "");
    let d = install(
        "consumer",
        &format!("(threads (law {}))", dialect_hash(&law)),
    );
    let mut t = monitor(&d, &format!("(law {})", source.root().0));
    let sealed = t.thread_root().unwrap();
    let mut db = Evidence::default();
    let names = BoundThreads::new(sealed.cast(), &db);
    assert_eq!(names.address("other"), Err(Verdict::Invalid));
    assert!(matches!(names.root("law"), Err(Verdict::Unknown)));
    assert_eq!(t.step().unwrap().state, Pending);
    db.insert_thread(source.thread_root().unwrap()).unwrap();
    let names = BoundThreads::new(sealed.cast(), &db);
    assert_eq!(
        names.root("law").unwrap().cast().singleton["authority"].0,
        "@a"
    );
    t.provide_thread(source.thread_root().unwrap()).unwrap();
    assert_eq!(t.step().unwrap().state, Accepted);
}

#[test]
fn names_resolve_before_signing_and_export_without_the_registry() {
    use cbcl_core::{
        canonical::{dialect_canonical_bytes, dialect_name},
        dialect::DialectRegistry,
        r4::{check_r4, R4Result, Signer},
    };
    // A byte-for-byte signing probe makes differences in the preimage visible.
    struct Echo;
    impl Signer for Echo {
        fn sign(&self, data: &[u8]) -> Vec<u8> {
            data.to_vec()
        }
        fn verify(&self, data: &[u8], signature: &[u8]) -> bool {
            data == signature
        }
    }
    let source = src("accreditation", "");
    let named = src("treasury", "(threads (registry accreditation))");
    let bundle = format!("(dialects {source} {named})");
    let compiled = parse_and_install_dialect(&parse(&bundle).unwrap()).unwrap();
    let upstream = compiled.get(1).unwrap();
    let pin = dialect_hash(upstream);
    assert_ne!(dialect_name(upstream), pin);
    let leaf = compiled.get(2).unwrap();
    assert_eq!(leaf.threads[0].dialect.as_str(), pin);
    assert_eq!(
        cbcl_parser::state_exports::dialect_hash_str(&bundle).unwrap(),
        dialect_name(leaf)
    );
    let canonical = src("treasury", &format!("(threads (registry {pin}))"));
    let quoted = src("treasury", &format!(r#"(threads (registry "{pin}"))"#));
    let signature = Echo.sign(&dialect_canonical_bytes(leaf));
    for spelling in [&canonical, &quoted] {
        let mut explicit = cbcl_parser::parse_dialect(&parse(spelling).unwrap()).unwrap();
        assert_eq!(dialect_canonical_bytes(&explicit), signature);
        assert_eq!(dialect_hash(&explicit), dialect_hash(leaf));
        explicit.signature = Some(signature.clone());
        assert_eq!(check_r4(&explicit, &Echo), R4Result::Valid);
        DialectRegistry::new()
            .install_with_signer(explicit, &Echo)
            .unwrap();
    }
    let text = cbcl_parser::define_text_str(&bundle).unwrap();
    assert_eq!(text, cbcl_parser::define_text_str(&quoted).unwrap());
    assert_eq!(text, cbcl_parser::define_text_str(&canonical).unwrap());
    assert!(text.contains(&format!("(threads (registry {pin}))")));
    assert!(!text.contains("accreditation"));
    let independent = parse_and_install_dialect(&parse(&text).unwrap()).unwrap();
    assert_eq!(independent.get(1).unwrap(), leaf);
    let described: serde_json::Value =
        serde_json::from_str(&cbcl_parser::describe_dialect_str(&bundle).unwrap()).unwrap();
    assert_eq!(described["threads"][0]["dialect"], pin);
    assert_eq!(described["text"], text);

    // Source changes, including a change under the very same name, are
    // committed transitively and invalidate the former signature.
    let updated = bundle.replacen("@council", "@another", 1);
    let new = parse_and_install_dialect(&parse(&updated).unwrap()).unwrap();
    let mut changed = new.get(2).unwrap().clone();
    assert_ne!(dialect_hash(leaf), dialect_hash(&changed));
    changed.signature = Some(signature);
    assert_eq!(check_r4(&changed, &Echo), R4Result::Invalid);
}

#[test]
fn unresolved_names_and_unverified_pins_cannot_cross_the_signing_boundary() {
    use cbcl_core::{
        dialect::DialectRegistry,
        threads::{DialectPin, ThreadDecl},
    };
    let source = src("registry", "");
    let other = src("registry", "(witness cast (= 1 1))");
    let consumer = src("treasury", "(threads (x registry))");
    let form = parse(&consumer).unwrap();
    assert!(cbcl_parser::parse_dialect(&form)
        .unwrap_err()
        .contains("unknown thread dialect"));
    for (bundle, reason) in [
        (format!("(dialects {consumer} {source})"), "unknown"),
        (
            format!("(dialects {source} {other} {consumer})"),
            "ambiguous",
        ),
        (
            format!("(dialects {other} {source} {consumer})"),
            "ambiguous",
        ),
        (
            format!(
                "(dialects {} {consumer})",
                src("registry", "(threads (x treasury))")
            ),
            "unknown",
        ),
    ] {
        let err = parse_and_install_dialect(&parse(&bundle).unwrap()).unwrap_err();
        assert!(err.contains(reason), "{err}");
    }
    let valid = install("registry", "");
    let pin = dialect_hash(&valid);
    for clauses in [
        format!("(threads (x {pin}) (x {pin}))"),
        format!("(threads (x {pin})) (threads (y {pin}))"),
        format!("(threads (x {}))", &pin[..68]),
    ] {
        assert!(cbcl_parser::parse_dialect(&parse(&src("top", &clauses)).unwrap()).is_err());
    }
    let explicit = src("treasury", &format!("(threads (x {pin}))"));
    let bundle = format!("(dialects {source} {other} {explicit})");
    assert!(parse_and_install_dialect(&parse(&bundle).unwrap()).is_ok());
    let mut untrusted = valid.clone();
    untrusted.hash = Some(cbcl_core::multihash::encode(&[42; 32]));
    let mut registry = DialectRegistry::new();
    registry.install(untrusted).unwrap();
    let err = cbcl_parser::parse_dialect_with_registry(&form, &registry).unwrap_err();
    assert!(err.contains("unverified thread dialect hash"), "{err}");

    let json = |dialect: &str| serde_json::json!({"name":"x","dialect":dialect});
    for bad in ["registry", "f1220", &pin.to_uppercase(), &pin[..68]] {
        assert!(DialectPin::try_from(bad.to_string()).is_err());
        assert!(serde_json::from_value::<ThreadDecl>(json(bad)).is_err());
    }
    let decoded: ThreadDecl = serde_json::from_value(json(&pin)).unwrap();
    assert_eq!(serde_json::to_value(decoded).unwrap(), json(&pin));
}

#[test]
#[ignore = "requires the Lean build, run in proof CI"]
fn thread_pins_match_live_lean() {
    use cbcl_core::dialect::DialectRegistry;
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "ThreadPinsOracle.lean"])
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

    let a = install("registry", "");
    let changed = src("registry", "").replace("@council", "@another");
    let b = parse_and_install_dialect(&parse(&changed).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone();
    let mut mislabeled = a.clone();
    mislabeled.hash = b.hash.clone();
    let entries = [None, Some(&a), Some(&b), Some(&mislabeled)];
    let first = monitor(&a, "");
    let second = monitor(&b, "");
    let mut count = 0;
    for (i, left) in entries.into_iter().enumerate() {
        for (j, right) in entries.into_iter().enumerate() {
            let mut registry = DialectRegistry::new();
            for d in [left, right].into_iter().flatten() {
                registry.install(d.clone()).unwrap();
            }
            for target in ["registry", &dialect_hash(&a), &dialect_hash(&b)] {
                let form = parse(&src("top", &format!("(threads (x {target}))"))).unwrap();
                let compiled = cbcl_parser::parse_dialect_with_registry(&form, &registry);
                for (k, supplied) in [None, Some(&first), Some(&second)].into_iter().enumerate() {
                    let verdict = match &compiled {
                        Err(_) => 'X',
                        Ok(d) => {
                            // Replay with neither the authoring registry nor its names.
                            let mut fresh = DialectRegistry::new();
                            fresh.install(d.clone()).unwrap();
                            let address = &supplied.unwrap_or(&first).root().0;
                            let mut consumer =
                                monitor(fresh.get(1).unwrap(), &format!("(x {address})"));
                            if let Some(source) = supplied {
                                consumer
                                    .provide_thread(source.thread_root().unwrap())
                                    .unwrap();
                            }
                            match consumer.step().unwrap().state {
                                Accepted => 'V',
                                Rejected(_) => 'I',
                                Pending => 'U',
                            }
                        }
                    };
                    assert_eq!(
                        expected.next(),
                        Some(verdict),
                        "entries {i},{j}, target {target}, source {k}"
                    );
                    count += 1;
                }
            }
        }
    }
    assert_eq!(count, 144);
    assert_eq!(expected.next(), None);
}
