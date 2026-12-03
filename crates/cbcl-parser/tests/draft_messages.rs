//! Exercise draft examples whose syntax alone cannot establish the stated result.
use cbcl_core::{
    dialect::DialectRegistry,
    evaluator::evaluate,
    message::{Message, WrapperType},
    projection::verify_causal_for_role,
    protocol::VerificationResult,
    role::{parse_wrapper_cast, Endpoint},
    store::{ContentHash, ThreadId, ThreadedMessageStore},
    typed_addr::typed_root,
};
use cbcl_parser::{parse, parse_dialect, parse_message};

const DRAFT: &str = include_str!("../../../IETF/draft-oconnor-cbcl.md");

fn blocks_after(heading: &str) -> impl Iterator<Item = &str> {
    let (_, section) = DRAFT.split_once(heading).expect("draft section");
    section.split("~~~").skip(1).step_by(2).map(str::trim)
}

#[test]
fn shipment_invocation_expands_to_the_published_message() {
    let mut blocks = blocks_after("{#shipment-expansion}");
    let definition = format!(
        "(define shipping (cbcl) @author {})",
        blocks.next().unwrap()
    );
    let mut registry = DialectRegistry::new();
    registry
        .install(parse_dialect(&parse(&definition).unwrap()).unwrap())
        .unwrap();
    let invocation = parse_message(&parse(blocks.next().unwrap()).unwrap()).unwrap();
    let expected = parse(blocks.next().unwrap()).unwrap();
    assert_eq!(evaluate(&invocation, &registry).unwrap().expanded, expected);
}

#[test]
fn escrow_opener_and_signed_offer_conform_to_the_published_cast() {
    let mut blocks = blocks_after("## A Role-Bearing Dialect\n");
    let dialect = parse_dialect(&parse(blocks.next().unwrap()).unwrap()).unwrap();
    let mut registry = DialectRegistry::new();
    registry.install(dialect).unwrap();
    let dialect = registry.find_by_name("escrow-roles").unwrap();
    let opener = parse_message(&parse(blocks.next().unwrap()).unwrap()).unwrap();
    let Message::Wrapped {
        wrapper: WrapperType::WithRoles,
        params,
        content,
    } = &opener
    else {
        panic!("expected a cast-bearing opener");
    };
    let cast = parse_wrapper_cast(params, &dialect.roles).unwrap();
    let endpoint = Endpoint {
        role: "buyer".into(),
        occupant: None,
    };
    let root = ContentHash(typed_root(&opener));
    let store = ThreadedMessageStore::new();
    let thread = ThreadId("deal-1".into());
    assert_eq!(
        opener.innermost_simple().unwrap().thread(),
        Some(thread.0.as_str())
    );
    // The wrapper checks the nomination. The signed offer checks sender and recipients.
    for message in [&opener, content.as_ref()] {
        assert_eq!(
            verify_causal_for_role(message, &endpoint, dialect, &cast, &store, &thread, &root),
            VerificationResult::Valid
        );
    }
}
