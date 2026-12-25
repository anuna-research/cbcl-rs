//! Executable correspondence with LeanCbcl.Witness.Quorum. Test profiles
//! recognize the signed statement and typed amount, using fixture keys.
use super::*;
use cbcl_core::{
    canonical::dialect_hash,
    message::Message,
    witness::{self, Evidence, Profiles, Verdict},
};

const OWNER: &str = "@treasury";
const THREAD: &str = "coin-1";

struct Permit;
impl Profiles for Permit {
    fn language(&self, name: &str, _: &str, _: witness::Phase) -> Option<&witness::LanguageModule> {
        static MODULE: std::sync::OnceLock<witness::LanguageModule> = std::sync::OnceLock::new();
        (name == "permit-v1").then(|| {
            MODULE.get_or_init(|| {
                witness::LanguageModule::new(include_bytes!("../witness_fixture.wasm")).unwrap()
            })
        })
    }
}

#[derive(Default)]
struct Host {
    auth: Auth,
    evidence: Evidence,
}
impl Authentication for Host {
    fn authenticate_act(&self, a: &Act) -> bool {
        self.auth.authenticate_act(a)
    }
    fn verify(&self, key: &str, bytes: &[u8], signature: &[u8]) -> bool {
        self.auth.verify(key, bytes, signature)
    }
    fn witness_inputs(&self) -> Option<(&Evidence, &dyn Profiles)> {
        Some((&self.evidence, &Permit))
    }
}
impl Host {
    fn accept(&mut self, a: &Act) {
        self.auth.acts.insert((a.address.clone(), a.signer.clone()));
    }
}

fn coin() -> Dialect {
    dialect(&COIN.replace("(floor 0)","(floor 0) (ceiling 2000) (certification quorum-budget (validators @v0 @v1 @v2 @v3))")
        .replace("(initial-rights open :allocations)","(initial-rights open :allocations) (initial-headroom open :capacity)")
        .replace("(to name allocations)","(to name allocations capacity)")
        .replace(":allocations allocations))",":allocations allocations :capacity capacity))")
        .replace("(require :allocations list)","(require :allocations list) (require :capacity list)")
        .replace("  (state", "  (predicate permit (amount) (lang permit-v1 (semantics \"f122009a4e05635dc8b0558fa2777e58add328a5391127b9d24e1dd29adb37bd7951c\" 5000000)))
          (witness cast (= (count (role holder)) 3))
          (witness (act open) (= (content :name) \"Example Coin\"))
          (witness (act pay) (verify permit (content :amount)))
          (witness (act burn) (verify permit (content :amount)))
          (witness (act mint) (verify permit (content :amount)))
          (state"))
}

fn genesis(d: &Dialect, cast: &str, open: &str, host: &mut Host) -> Vec<Act> {
    let root = act(
        &format!(
            r#"(with-roles ((issuer @treasury) (holder @treasury @alice @bob))
        :dialect "{}" {cast} (signed @treasury (hello :thread "coin-1" :caused-by begin)))"#,
            dialect_hash(d)
        ),
        OWNER,
    );
    let opener = act(
        &format!(
            r#"(signed @treasury (lang {} (open (@alice @bob @treasury)
        :name "Example Coin" :allocations ((@treasury 1000) (@alice 0) (@bob 0))
        :capacity ((@treasury 1000) (@alice 0) (@bob 0)) {open}
        :from @treasury :thread "coin-1" :caused-by {})))"#,
            d.name, root.address
        ),
        OWNER,
    );
    host.accept(&root);
    host.accept(&opener);
    vec![root, opener]
}

#[test]
fn authenticated_genesis_requires_both_scopes() {
    let d = coin();
    let mut host = Host::default();
    for (cast, open, ok) in [
        ("", ":witness ()", false),
        (":witness ()", "", false),
        (":witness ()", ":witness ()", true),
    ] {
        let acts = genesis(&d, cast, open, &mut host);
        let inst = Instance::new(&d, ThreadId(THREAD.into()), &acts).unwrap();
        let result = Context::from_instance(&inst, "coins", None, &host);
        assert_eq!(result.is_ok(), ok, "{:?}", result.err());
    }
}

fn replace_field(a: &Act, field: &str, data: SExpr) -> Act {
    let mut m = a.message.clone();
    let Message::Wrapped { content, .. } = &mut m else {
        panic!()
    };
    let Message::Dialect { inner, .. } = content.as_mut() else {
        panic!()
    };
    let Message::Simple { params, .. } = inner.as_mut() else {
        panic!()
    };
    let i = params
        .iter()
        .position(|x| matches!(x,SExpr::Atom(Atom::Keyword(k)) if k==field))
        .unwrap();
    params[i + 1] = data;
    Act::from_message(m, OWNER).unwrap()
}

struct Network {
    host: Host,
    ctx: Context,
    journal: Memory,
    replicas: Vec<Replica>,
    acts: [Act; 5],
    object: SExpr,
}
impl Network {
    fn new() -> Self {
        let d = coin();
        let mut host = Host::default();
        let base = genesis(&d, ":witness ()", ":witness ()", &mut host);
        let inst = Instance::new(&d, ThreadId(THREAD.into()), &base).unwrap();
        let ctx = Context::from_instance(&inst, "coins", None, &host).unwrap();
        let mut journal = Memory::default();
        let replicas: Vec<_> = (0..4)
            .map(|i| {
                Replica::initialize(
                    ctx.clone(),
                    &format!("@v{i}"),
                    Limits::default(),
                    &mut journal,
                )
                .unwrap()
            })
            .collect();
        let make = |verb: &str, amount: i64, nonce: &str| {
            let message = replicas[0]
                .intend_with_witness(
                    &inst,
                    &AgentKey(OWNER.into()),
                    verb,
                    fields((verb == "pay").then_some("@bob"), amount),
                    nonce,
                    WitnessAuthor {
                        evidence: &host.evidence,
                        profiles: &Permit,
                        present: &|challenge| {
                            Ok(parse(&format!(
                                r#"((@treasury :permit (inline ("{challenge}" {amount}))))"#
                            ))
                            .unwrap())
                        },
                    },
                )
                .unwrap();
            Act::from_message(message, OWNER).unwrap()
        };
        let first = make("pay", 600, "first");
        let object = first.fields["witness"].clone();
        let reference = replace_field(
            &first,
            "witness",
            parse(&format!(r#"(ref "{}")"#, witness::address(&object))).unwrap(),
        );
        let replay = replace_field(
            &first,
            cbcl_core::escrow::NONCE,
            SExpr::Atom(Atom::Str("other".into())),
        );
        let acts = [
            reference,
            replay,
            make("pay", 600, "second"),
            make("burn", 50, "burn"),
            make("mint", 600, "mint"),
        ];
        for a in &acts {
            host.accept(a);
        }
        Self {
            host,
            ctx,
            journal,
            replicas,
            acts,
            object,
        }
    }

    fn deliver(&mut self) {
        self.host
            .evidence
            .insert(&witness::address(&self.object), self.object.clone())
            .unwrap();
    }
}

#[test]
fn candidate_requires_authenticated_exact_statement() {
    let mut n = Network::new();
    for (tx, expected) in [
        (0, Verdict::Unknown),
        (1, Verdict::Invalid),
        (2, Verdict::Valid),
    ] {
        let a = &n.acts[tx];
        assert_eq!(
            n.replicas[0].candidate_verdict(a, &n.host).unwrap(),
            expected
        );
        if expected != Verdict::Valid {
            let before = n.journal.logs.clone();
            assert!(n.replicas[0]
                .register(a.clone(), &mut n.journal, &n.host)
                .is_err());
            let publication = n.replicas[0].publication(a).unwrap();
            let result = n.replicas[0].prepare_publication(&publication, &mut n.journal, &n.host);
            if expected == Verdict::Unknown {
                assert!(matches!(result, Ok(PublicationResult::Pending { .. })));
            } else {
                assert!(result.is_err());
            }
            assert!(n.replicas[0]
                .prepare_operation(&a.address, &mut n.journal, &n.host)
                .is_err());
            assert_eq!(before, n.journal.logs);
        }
    }
    n.deliver();
    let a = &n.acts[0];
    assert_eq!(
        n.replicas[0].candidate_verdict(a, &n.host).unwrap(),
        Verdict::Valid
    );
    assert!(n.replicas[0]
        .candidate_verdict(a, &Host::default())
        .is_err());
    assert_eq!(
        n.replicas[0]
            .candidate_verdict(&n.acts[2], &n.host.auth)
            .unwrap(),
        Verdict::Unknown
    );
    n.replicas[0]
        .register(a.clone(), &mut n.journal, &n.host)
        .unwrap();
    assert!(Replica::recover(
        n.ctx.clone(),
        "@v0",
        Limits::default(),
        &n.journal,
        &n.host.auth
    )
    .is_err());
    Replica::recover(n.ctx, "@v0", Limits::default(), &n.journal, &n.host).unwrap();
}

// Run each action at all three honest voters, deliver a complete certificate
// to all four replicas, then recover a voter from its durable journal.
impl Network {
    fn batch(&mut self, action: &str, tx: usize) -> bool {
        if action == "deliver" {
            self.deliver();
            return true;
        }
        let a = &self.acts[tx];
        let id = &a.address;
        let host = &self.host;
        let j = &mut self.journal;
        if action == "release" {
            for r in &mut self.replicas[..3] {
                r.release(id, j, host).unwrap();
            }
            return true;
        }
        let kind = match action {
            "sign" => VoteKind::Operation,
            "effect" => VoteKind::Effects,
            "cancel" => VoteKind::Cancel,
            _ => panic!("bad trace command {action}"),
        };
        let mut votes = Vec::new();
        for (i, r) in self.replicas.iter_mut().enumerate() {
            let registration = r.register(a.clone(), j, host);
            if i == 3 {
                assert_eq!(
                    registration.is_ok(),
                    r.candidate_verdict(a, host).unwrap() == Verdict::Valid
                );
                break;
            }
            let result = registration.and_then(|_| match action {
                "sign" => r.prepare_operation(id, j, host),
                "effect" => r.prepare_effects(id, j, host),
                "cancel" => {
                    r.prepare_cancel(sign(self.ctx.cancellation_request(OWNER, id)?), j, host)
                }
                _ => unreachable!(),
            });
            if let Ok(request) = result {
                votes.push(sign(request));
            }
        }
        if votes.is_empty() {
            return false;
        }
        assert_eq!(votes.len(), 3, "synchronized voters must agree");
        let qc = Certificate {
            kind,
            payload: id.clone(),
            votes,
        };
        for r in &mut self.replicas {
            r.receive(qc.clone(), j, host).unwrap();
        }
        true
    }

    fn step(&mut self, action: &str, tx: usize) -> String {
        let ok = self.batch(action, tx);
        let first = &self.replicas[0];
        let act = &self.acts[tx];
        let verdict = match first.candidate_verdict(act, &self.host).unwrap() {
            Verdict::Valid => "valid",
            Verdict::Unknown => "unknown",
            Verdict::Invalid => "invalid",
        };
        let view = first.finalized_view().unwrap();
        let recovered = Replica::recover(
            self.ctx.clone(),
            "@v0",
            Limits::default(),
            &self.journal,
            &self.host,
        )
        .unwrap();
        for r in self.replicas.iter().skip(1).chain([&recovered]) {
            assert_eq!(r.finalized_view().unwrap(), view);
            for k in [VoteKind::Operation, VoteKind::Effects, VoteKind::Cancel] {
                assert_eq!(
                    r.certificate(k, &act.address),
                    first.certificate(k, &act.address)
                );
            }
        }
        let has = |kind| first.certificate(kind, &act.address).is_some();
        let row = format!(
            "{action} {tx} {verdict} {ok} {} {} {} {} {} {}",
            has(VoteKind::Operation),
            has(VoteKind::Effects),
            has(VoteKind::Cancel),
            view.rights[OWNER],
            view.headroom.unwrap()[OWNER],
            view.rights["@bob"]
        );
        self.replicas[0] = recovered;
        row
    }
}

#[test]
fn late_evidence_competing_spends_and_replay() {
    let mut n = Network::new();
    assert_eq!(
        n.step("sign", 0),
        "sign 0 unknown false false false false 1000 1000 0"
    );
    n.step("deliver", 0);
    assert_eq!(
        n.step("sign", 0),
        "sign 0 valid true true false false 1000 1000 0"
    );
    assert_eq!(
        n.step("sign", 2),
        "sign 2 valid false false false false 1000 1000 0"
    );
    for _ in 0..2 {
        assert_eq!(
            n.step("effect", 0),
            "effect 0 valid true true true false 400 1000 600"
        );
    }
}

// Compare the actual context, registration and voting path to every row of
// the Lean gate matrix. Omitted genesis attachments are invalid. An unfilled
// content reference at any scope stays unknown.
fn matrix_vote(n: &Network, authorized: bool, root: &str, open: &str, operation: &str) -> bool {
    let missing = format!(
        r#":witness (ref "{}")"#,
        witness::address(&SExpr::List(vec![]))
    );
    let attachment = |v: &str| match v {
        "valid" => ":witness ()",
        "invalid" => "",
        "unknown" => missing.as_str(),
        _ => panic!("unexpected verdict {v}"),
    };
    let d = coin();
    let mut host = Host::default();
    let base = genesis(&d, attachment(root), attachment(open), &mut host);
    let inst = Instance::new(&d, ThreadId(THREAD.into()), &base).unwrap();
    let ctx = match Context::from_instance(&inst, "coins", None, &host) {
        Ok(ctx) => ctx,
        Err(reason) => {
            let first = if root == "valid" { open } else { root };
            assert_eq!(
                reason,
                match first {
                    "unknown" => "genesis witness pending",
                    "invalid" => "invalid genesis witness",
                    _ => panic!("unexpected error {reason}"),
                }
            );
            return false;
        }
    };
    assert_eq!(ctx.id(), n.ctx.id());
    let mut log = Memory::default();
    let mut replica = Replica::initialize(ctx, "@v0", Limits::default(), &mut log).unwrap();
    let a = &n.acts[match operation {
        "valid" => 2,
        "invalid" => 1,
        "unknown" => 0,
        _ => panic!("unexpected verdict {operation}"),
    }];
    if authorized {
        host.accept(a);
    }
    replica
        .register(a.clone(), &mut log, &host)
        .and_then(|_| replica.prepare_operation(&a.address, &mut log, &host))
        .is_ok()
}

#[test]
#[ignore = "requires a built Lean workspace"]
fn compare_live_lean_quorum() {
    let out = std::process::Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean-cbcl"))
        .args(["env", "lean", "--run", "WitnessQuorumOracle.lean"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let mut n = Network::new();
    let mut steps = 0;
    let mut matrix = BTreeSet::new();
    for line in std::str::from_utf8(&out.stdout).unwrap().lines() {
        if line == "reset" {
            n = Network::new();
            continue;
        }
        let mut words = line.split_whitespace();
        let action = words.next().unwrap();
        if action == "gate" {
            let authorized = words.next().unwrap().parse().unwrap();
            let root = words.next().unwrap();
            let open = words.next().unwrap();
            let operation = words.next().unwrap();
            assert!(matrix.insert((authorized, root, open, operation)));
            let result = matrix_vote(&n, authorized, root, open, operation);
            assert_eq!(
                result,
                words.next().unwrap().parse::<bool>().unwrap(),
                "{line}"
            );
            continue;
        }
        let tx = words.next().unwrap().parse().unwrap();
        assert_eq!(n.step(action, tx), line, "diverged at transition {steps}");
        steps += 1;
    }
    assert_eq!(matrix.len(), 54);
    assert_eq!(steps, 102);
}
