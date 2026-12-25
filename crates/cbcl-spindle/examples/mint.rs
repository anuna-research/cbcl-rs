//! Run with cargo run -p cbcl-spindle --example mint
//! The keys here stand for authors already authenticated by the transport.
use cbcl_core::{state::Act, store::ThreadId};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message, state_exports::admit_with_verifier,
};
fn main() {
    let dialects =
        parse_and_install_dialect(&parse(include_str!("treasury.cbcl")).unwrap()).unwrap();
    let d = dialects.get(1).unwrap();
    for (signer, recipient, amount, thread) in [
        ("@alice", "@room", 9, "t"),
        ("@bob", "@room", 9, "t"),
        ("@alice", "@other", 9, "t"),
        ("@alice", "@room", 10, "t"),
        ("@alice", "@room", 9, "u"),
    ] {
        let ast = parse(&format!(
            "(signed {signer} (lang treasury
              (mint {recipient} :amount {amount} :thread {thread} :caused-by begin :witness ())))"
        ))
        .unwrap();
        let act = Act::from_message(parse_message(&ast).unwrap(), signer).unwrap();
        let status = admit_with_verifier(
            d,
            &ThreadId(thread.into()),
            &[],
            &act,
            cbcl_spindle::module(),
        );
        println!("{signer} → {recipient} amount {amount} thread {thread}  {status:?}");
    }
}
