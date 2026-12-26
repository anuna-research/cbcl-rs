//! Public test keys. In production the registrar supplies the signed
//! envelopes and the receiving transport authenticates the outer mint.
use cbcl_core::{
    canonical::{canonical_encode, dialect_hash},
    dialect::Dialect,
    message::Message,
    multikey::{Multikey, PublicKeyCodec},
    sexpr::SExpr,
    state::{wire_address, Act},
    store::ThreadId,
    witness::{Request, Verdict, Verifier},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_verifier, Admission},
};
use cbcl_thread::{module, transcript};
use ed25519_dalek::{Signer, SigningKey};

const SOURCE: &str = include_str!("accreditation.cbcl");
fn install(definition: &str) -> Dialect {
    parse_and_install_dialect(&parse(definition).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}
fn actor(key: &SigningKey) -> String {
    format!(
        "@{}",
        Multikey::new(PublicKeyCodec::Ed25519, key.verifying_key().as_bytes())
            .unwrap()
            .to_multibase()
    )
}
fn msg(s: &str) -> Message {
    parse_message(&parse(s).unwrap()).unwrap()
}
fn sign(msg: &Message, key: &SigningKey) -> [u8; 64] {
    key.sign(&canonical_encode(&SExpr::from(msg))).to_bytes()
}
struct Registry {
    authority: String,
    definition: String,
    dialect: String,
    root: String,
    data: SExpr,
}

fn issue(source: &str, key: &SigningKey, who: &str, proof: &str) -> Registry {
    let authority = actor(key);
    let dialect = dialect_hash(&install(source));
    let nomination = msg(&format!(
        r#"(with-roles ((registrar {authority}) (reader @auditor))
        :dialect "{dialect}" (signed {authority} (hello :thread "season" :caused-by begin)))"#
    ));
    let root = wire_address(&nomination);
    let act = msg(&format!(
        r#"(signed {authority} (lang accreditation
        (accredit @auditor :who {who} :thread "season" :caused-by {root} {proof})))"#
    ));
    let data = transcript(
        parse(source).unwrap(),
        [
            (&nomination, &sign(&nomination, key)),
            (&act, &sign(&act, key)),
        ],
    );
    Registry {
        authority,
        definition: source.into(),
        dialect,
        root,
        data,
    }
}

fn treasury(source: &Registry, selector: &str, query: &str) -> String {
    format!(
        r#"(define treasury (cbcl) @council
  (extend mint (to amount) (tell to :amount amount))
  (shape mint (require :amount integer) (require :registry string))
  (protocol (then begin mint))
  (witness mint
    (lang cbcl :pin "{}"
      (verify
        (dialect "{}")
        (root {selector})
        {query}))))"#,
        module().semantics(),
        source.dialect
    )
}
fn selected(source: &Registry) -> String {
    format!(":registry (signed-by {})", source.authority)
}
struct Trace;
impl Verifier for Trace {
    fn verify(&self, req: &Request<'_>) -> Verdict {
        let (verdict, reason) = module().explain(req);
        if let Some(reason) = reason {
            eprintln!("{verdict:?} — {reason}")
        }
        verdict
    }
}
fn mint(d: &Dialect, actor: &str, root: &str, data: &SExpr) -> Admission {
    let message = msg(&format!(
        r#"(signed {actor} (lang treasury (mint @room :amount 10
        :registry "{root}" :thread "coins" :caused-by begin :witness {data})))"#
    ));
    let act = Act::from_message(message, actor).unwrap();
    admit_with_verifier(d, &ThreadId("coins".into()), &[], &act, &Trace)
}
fn main() {
    let registrar = SigningKey::from_bytes(&[7; 32]);
    let source = issue(SOURCE, &registrar, "@alice", "");
    let definition = treasury(&source, &selected(&source), "(member issuers ?signer)");
    let d = install(&definition);
    module().check(&d, Some("mint")).unwrap();
    println!(
        "{}\n{}\n\n:registry \"{}\"\n:witness {}",
        source.definition, definition, source.root, source.data
    );
    for signer in ["@alice", "@bob"] {
        let result = mint(&d, signer, &source.root, &source.data);
        println!("{signer} {result:?}");
        assert_eq!(matches!(result, Admission::Accepted), signer == "@alice");
    }
}

#[cfg(test)]
#[path = "registry/tests.rs"]
mod tests;
