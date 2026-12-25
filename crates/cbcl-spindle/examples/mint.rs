//! Run with cargo run -p cbcl-spindle --example mint
//! The keys here stand for authors already authenticated by the transport.
use cbcl_core::{
    state::Act,
    store::{ContentHash, ThreadId},
};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message, state_exports::admit_with_evidence,
};
use cbcl_spindle::Spindle;
use cbcl_witness::{self as witness, Evidence};

fn main() {
    let dialects =
        parse_and_install_dialect(&parse(include_str!("treasury.cbcl")).unwrap()).unwrap();
    let d = dialects.get(1).unwrap();
    let profiles = Spindle::new();
    witness::validate_with_profiles(d, &profiles).unwrap();
    for sender in ["@alice", "@bob"] {
        let ast = parse(&format!(
            "(signed {sender} (lang treasury
              (mint @room :amount 9 :thread t :caused-by begin :witness ())))"
        ))
        .unwrap();
        let act = Act::from_message(parse_message(&ast).unwrap(), sender).unwrap();
        let status = admit_with_evidence(
            d,
            &ThreadId("t".into()),
            &[],
            &act,
            &Evidence::default(),
            &profiles,
        );
        println!("{sender} {status:?}");
        if !matches!(status, cbcl_parser::state_exports::Admission::Accepted) {
            let report = witness::explain(
                d,
                &act.message,
                &Default::default(),
                &ContentHash(String::new()),
                &Evidence::default(),
                &profiles,
            );
            println!("{report}");
        }
    }
}
