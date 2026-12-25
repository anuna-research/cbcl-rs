//! Exercise the production signer boundary with an authenticated-act fixture.
//! No committee signature is accepted or synthesized by the fixture.
use cbcl_core::{
    canonical::dialect_hash,
    intend::Instance,
    quorum::{Authentication, Context, Event, Journal, Limits, Replica, WitnessAuthor},
    role::AgentKey,
    sexpr::{Atom, SExpr},
    state::Act,
    store::ThreadId,
    witness::{Evidence, Profiles, Verdict},
};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_spindle::Spindle;
use std::collections::BTreeMap;

const KEY: &str = "@treasury";
fn signed(s: &str) -> Act {
    Act::from_message(parse_message(&parse(s).unwrap()).unwrap(), KEY).unwrap()
}

#[derive(Default)]
struct Host {
    objects: Evidence,
    verifier: Spindle,
    admitted: Vec<Act>,
}
impl Authentication for Host {
    fn authenticate_act(&self, a: &Act) -> bool {
        self.admitted.contains(a)
    }
    fn verify(&self, _: &str, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn witness_inputs(&self) -> Option<(&Evidence, &dyn Profiles)> {
        Some((&self.objects, &self.verifier))
    }
}

#[derive(Default)]
struct Memory(Option<Vec<Event>>);
impl Journal for Memory {
    fn load(&self, _: &str, _: &str) -> Result<Option<Vec<Event>>, String> {
        Ok(self.0.clone())
    }
    fn append(&mut self, _: &str, _: &str, n: Option<u64>, e: &Event) -> Result<(), String> {
        if n != self.0.as_ref().map(|xs| xs.len() as u64) {
            return Err("stale writer".into());
        }
        self.0.get_or_insert_default().push(e.clone());
        Ok(())
    }
}

#[test]
fn exact_payment_gate_precedes_budget_and_replays() {
    payment(None);
}

#[test]
fn recovery_rechecks_bound_registry_before_replaying_reservations() {
    use cbcl_core::{
        admission::{AdmissionGate, AdmissionMonitor},
        message::Message,
        role::Endpoint,
        state::wire_address,
        store::ContentHash,
    };
    struct Gate;
    impl AdmissionGate for Gate {
        fn authenticate(&self, m: &Message) -> Result<ContentHash, String> {
            Ok(ContentHash(wire_address(m)))
        }
    }
    let registry =
        parse_and_install_dialect(&parse(include_str!("../examples/accreditation.cbcl")).unwrap())
            .unwrap();
    let d = registry.get(1).unwrap();
    let root = parse_message(
        &parse(&format!(
            r#"(with-roles ((registrar @bank) (reader @alice))
          :dialect "{}" :witness () (signed @bank (hello :thread "registry" :caused-by begin)))"#,
            dialect_hash(d)
        ))
        .unwrap(),
    )
    .unwrap();
    let monitor = AdmissionMonitor::new(
        d.clone(),
        Endpoint {
            role: "registrar".into(),
            occupant: None,
        },
        root,
        Gate,
    )
    .unwrap();
    payment(Some(monitor.thread_root().unwrap()));
}

fn payment(source: Option<cbcl_core::threads::ThreadRoot>) {
    let src = include_str!("../../../dialects/example-coin.cbcl")
        .replace(
            "(floor 0)",
            "(floor 0) (certification quorum-budget (validators @v0 @v1 @v2 @v3))",
        )
        .replace(
            "(state",
            "(theory payment (lang spindle
              (semantics \"f1220e1ce35bcbbc1ee9c2b40b5ef3bdac9f7ec5078c52bc9db504163b9de2ca32be9\" 5000000)
              (predicate pay ((payer symbol) (recipient symbol) (amount integer)))
              (given (may (pay @treasury @bob 50)))
              (given (forbidden (pay @treasury @bob 51)))))
            (witness (act pay) (verify payment (may (pay ?sender ?recipient ?amount))))
            (state",
        );
    let src = if source.is_some() {
        let coin = src.replace(
            "(theory payment (lang spindle\n",
            "(threads (registry accreditation)) (theory payment (lang spindle\n",
        );
        let accreditation = include_str!("../examples/accreditation.cbcl");
        format!("(dialects {accreditation} {coin})")
    } else {
        src
    };
    let registry = parse_and_install_dialect(&parse(&src).unwrap()).unwrap();
    let d = registry.iter().last().unwrap();
    let root = signed(&format!(
        "(with-roles ((issuer @treasury) (holder @treasury @bob)) :dialect \"{}\"
        (signed @treasury (hello :thread coin :caused-by begin)))",
        dialect_hash(d)
    ));
    let root = if let Some(r) = &source {
        signed(&format!(
            "(with-threads ((registry {})) {})",
            r.address(),
            SExpr::from(&root.message)
        ))
    } else {
        root
    };
    let open = signed(&format!(
        "(signed @treasury (lang example-coin (open (@bob @treasury)
        :name \"Coin\" :allocations ((@treasury 1000) (@bob 0)) :from @treasury
        :thread coin :caused-by {})))",
        root.address
    ));
    let base = [root, open];
    let instance = Instance::new(d, ThreadId("coin".into()), &base).unwrap();
    let mut host = Host {
        admitted: base.to_vec(),
        ..Host::default()
    };
    if let Some(r) = &source {
        assert!(Context::from_instance(&instance, "coins", None, &host).is_err());
        host.objects.insert_thread(r.clone()).unwrap();
    }
    let context = Context::from_instance(&instance, "coins", None, &host).unwrap();
    let mut log = Memory::default();
    let mut replica =
        Replica::initialize(context.clone(), "@v0", Limits::default(), &mut log).unwrap();
    let make = |amount| {
        replica.intend_with_witness(
            &instance,
            &AgentKey(KEY.into()),
            "pay",
            BTreeMap::from([
                ("amount".into(), SExpr::Atom(Atom::Num(amount))),
                ("recipient".into(), SExpr::Atom(Atom::Symbol("@bob".into()))),
            ]),
            "nonce",
            WitnessAuthor {
                evidence: &host.objects,
                profiles: &host.verifier,
                present: &|_| Ok(SExpr::List(Vec::new())),
            },
        )
    };
    assert!(make(51).is_err());
    let allowed = Act::from_message(make(50).unwrap(), KEY).unwrap();
    let wire = cbcl_core::intend::canonical_text(&allowed.message);
    let denied = signed(&wire.replace(":amount 50", ":amount 51"));
    assert_ne!(allowed.address, denied.address);
    host.admitted.extend([allowed.clone(), denied.clone()]);
    let before = log.0.clone();
    assert_eq!(
        replica.candidate_verdict(&denied, &host).unwrap(),
        Verdict::Invalid
    );
    assert!(replica.register(denied.clone(), &mut log, &host).is_err());
    assert!(replica
        .prepare_operation(&denied.address, &mut log, &host)
        .is_err());
    assert_eq!(log.0, before);
    replica.register(allowed.clone(), &mut log, &host).unwrap();
    replica
        .prepare_operation(&allowed.address, &mut log, &host)
        .unwrap();
    if source.is_some() {
        let evidence = std::mem::take(&mut host.objects);
        assert!(Replica::recover(context.clone(), "@v0", Limits::default(), &log, &host).is_err());
        host.objects = evidence;
    }
    let mut recovered = Replica::recover(context, "@v0", Limits::default(), &log, &host).unwrap();
    let durable = log.0.clone();
    recovered
        .prepare_operation(&allowed.address, &mut log, &host)
        .unwrap();
    assert_eq!(log.0, durable);
}
