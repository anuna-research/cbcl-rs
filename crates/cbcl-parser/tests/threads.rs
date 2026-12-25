//! Fixture gate: host signatures are checked before delivery in production.
use cbcl_core::{
    admission::{
        AdmissionGate, AdmissionMonitor,
        AdmissionState::{Accepted, Pending, Rejected},
    },
    canonical::dialect_hash,
    dialect::Dialect,
    message::Message,
    role::Endpoint,
    sexpr::SExpr,
    state::{wire_address, Act},
    store::{ContentHash, ThreadId},
    witness::{self, Evidence, Scope, Verdict},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_evidence, Admission},
};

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
        "(threads (x a) (x b))",
        "(threads (x a)) (threads (y b))",
        "(threads (x \"bad\"))",
    ] {
        assert!(
            parse_and_install_dialect(&parse(&src("test", clause)).unwrap()).is_err(),
            "{clause}"
        );
    }
    let plain = install("consumer", "");
    let d = install("consumer", "(threads (registry registry))");
    assert_ne!(dialect_hash(&plain), dialect_hash(&d));
    assert_ne!(
        dialect_hash(&d),
        dialect_hash(&install("consumer", "(threads (registry other))"))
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
    let constitution = install("constitution", "");
    let c = monitor(&constitution, "");
    let law = c.root().0.clone();
    let registry = install("registry", "(threads (law constitution))");
    let r = monitor(&registry, &format!("(law {law})"));
    let treasury = install(
        "treasury",
        "(threads (registry registry) (law constitution))",
    );
    let bindings = format!("(registry {}) (law {law})", r.root().0);
    let mut t = monitor(&treasury, &bindings);
    let post = msg(&format!(
        "(signed @a (lang treasury (publish @b :thread r :caused-by {})))",
        t.root().0
    ));
    let id = t.receive(post.clone()).unwrap();
    assert!(t.drain_ready().is_empty());
    t.trust_thread_dialect(&registry).unwrap();
    t.trust_thread_dialect(&constitution).unwrap();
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
    for d in [&constitution, &registry] {
        db.trust_thread_dialect(d).unwrap()
    }
    db.insert_thread(c.thread_root().unwrap()).unwrap();
    db.insert_thread(r.thread_root().unwrap()).unwrap();
    assert_eq!(admit(&[], &root, &db), Admission::Accepted);
    assert_eq!(admit(&[root], &post, &db), Admission::Accepted);
}

#[test]
fn trust_cannot_be_installed_by_source_delivery() {
    let good = install("registry", "");
    let bad = install("registry", "(witness cast (= 1 1))");
    let child = AdmissionMonitor::new(
        bad.clone(),
        endpoint(),
        msg(&bare(&bad, "r", ":witness ()")),
        Gate,
    )
    .unwrap();
    let d = install("top", "(threads (x registry))");
    let link = format!("(x {})", child.root().0);
    let mut t = monitor(&d, &link);
    use cbcl_core::witness::Dependency;
    assert_eq!(
        t.explain_witness(t.root())
            .unwrap()
            .missing()
            .cloned()
            .collect::<Vec<_>>(),
        [Dependency::Thread(child.root().0.clone())]
    );
    t.provide_thread(child.thread_root().unwrap()).unwrap();
    assert_eq!(t.step().unwrap().state, Pending);
    assert_eq!(
        t.explain_witness(t.root())
            .unwrap()
            .missing()
            .cloned()
            .collect::<Vec<_>>(),
        [Dependency::TrustedDialect("registry".into())]
    );
    t.trust_thread_dialect(&good).unwrap();
    assert!(t.trust_thread_dialect(&bad).is_err());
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
        &install("consumer", "(threads (x registry))"),
        &format!("(x {})", source.root().0),
    );
    consumer.trust_thread_dialect(&d).unwrap();
    consumer
        .provide_thread(source.thread_root().unwrap())
        .unwrap();
    assert!(matches!(consumer.step().unwrap().state, Rejected(_)));
}

#[test]
fn verifier_sees_only_declared_aliases() {
    use cbcl_core::threads::BoundThreads;
    let law = install("law", "");
    let source = monitor(&law, "");
    let d = install("consumer", "(threads (law law))");
    let mut t = monitor(&d, &format!("(law {})", source.root().0));
    let sealed = t.thread_root().unwrap();
    let mut db = Evidence::default();
    db.trust_thread_dialect(&law).unwrap();
    let names = BoundThreads::new(sealed.cast(), &db);
    assert_eq!(names.address("other"), Err(Verdict::Invalid));
    assert!(matches!(names.root("law"), Err(Verdict::Unknown)));
    t.trust_thread_dialect(&law).unwrap();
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
