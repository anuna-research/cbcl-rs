use cbcl_core::sexpr::SExpr;
use cbcl_witness_wasm::{
    abi::{Request, SignedRequest},
    Scope,
};
use std::collections::BTreeMap;

#[test]
fn signer_is_required_exactly_during_evaluation() {
    let empty = BTreeMap::<&str, SExpr>::new();
    for evaluating in [false, true] {
        let call = evaluating.then_some((&empty, &empty, "proposal", "@subject", None::<SExpr>));
        let request = (
            "profile",
            Vec::<SExpr>::new(),
            SExpr::List(vec![]),
            Scope::Act,
            Vec::<String>::new(),
            call,
        );
        let mut bytes = [0u8; 128];
        let v1 = postcard::to_slice(&request, &mut bytes).unwrap();
        assert!(Request::decode(v1).is_some());
        assert!(SignedRequest::decode(v1).is_none());

        for signer in [None, Some("@signer")] {
            let v2 = postcard::to_slice(&(&request, signer), &mut bytes).unwrap();
            assert!(Request::decode(v2).is_none());
            let decoded = SignedRequest::decode(v2);
            assert_eq!(decoded.is_some(), evaluating == signer.is_some());
            if let Some(decoded) = decoded {
                assert_eq!(decoded.signer.as_deref(), signer);
                if let Some(call) = decoded.request.call {
                    assert_eq!(call.subject, "@subject");
                }
                let mut extra = v2.to_vec();
                extra.push(0);
                assert!(SignedRequest::decode(&extra).is_none());
            }
        }
    }
}
