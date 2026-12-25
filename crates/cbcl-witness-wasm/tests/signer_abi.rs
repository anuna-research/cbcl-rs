use cbcl_core::{
    message::Message,
    role::Cast,
    sexpr::{Atom, SExpr},
};
use cbcl_witness_wasm::{abi::Request, Scope};

#[test]
fn request_round_trip_preserves_types_and_rejects_trailing_data() {
    let atom = |s: &str| SExpr::Atom(Atom::Symbol(s.into()));
    let simple = Message::parse_lax(&SExpr::List(vec![atom("tell"), atom("@b")])).unwrap();
    let policy = [atom("opaque")];
    let request = (
        "profile",
        &policy[..],
        Scope::Act,
        "@signer",
        &simple,
        Cast::default(),
        "proposal",
        atom("proof"),
    );
    let mut bytes = [0u8; 512];
    let encoded = postcard::to_slice(&request, &mut bytes).unwrap();
    let decoded = Request::decode(encoded).unwrap();
    assert_eq!(decoded.signer, "@signer");
    assert_eq!(decoded.policy, policy);
    assert_eq!(decoded.simple, simple);
    assert!(decoded.evidence.is_symbol("proof"));
    let mut extra = encoded.to_vec();
    extra.push(0);
    assert!(Request::decode(&extra).is_none());
    assert!(Request::decode(&encoded[..encoded.len() - 1]).is_none());
}
