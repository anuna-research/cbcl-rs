//! Exercise the real Wasm interpreter through authenticated-act replay.
use cbcl_core::{state::Act, store::ThreadId};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_verifier, Admission},
};
use cbcl_witness_wasm::LanguageModule;

fn compile(body: &str) -> LanguageModule {
    let wasm = wat::parse_str(format!(
        r#"(module
        (memory (export "memory") 1 256)
        (global $len (mut i32) (i32.const 0))
        (func (export "cbcl_buffer") (param i32) (result i32)
          local.get 0 global.set $len i32.const 0)
        (func (export "cbcl_run") (result i32) {body}))"#
    ))
    .unwrap();
    LanguageModule::new(&wasm).unwrap()
}

fn check(module: &LanguageModule, pin: &str) -> Admission {
    let src = format!(
        r#"(define d (cbcl) @a (extend mint (to) (tell to))
        (protocol (then begin mint))
        (witness mint (lang test :pin "{pin}" (opaque data))))"#
    );
    let registry = parse_and_install_dialect(&parse(&src).unwrap()).unwrap();
    let msg = parse_message(
        &parse("(signed @a (lang d (mint @b :thread t :caused-by begin :witness ())))").unwrap(),
    )
    .unwrap();
    let act = Act::from_message(msg, "@a").unwrap();
    admit_with_verifier(
        registry.get(1).unwrap(),
        &ThreadId("t".into()),
        &[],
        &act,
        module,
    )
}

#[test]
fn pin_checked_before_execution_and_store_reset() {
    let module = compile("i32.const 0 i32.load8_u i32.const 4 i32.eq i32.const 1 i32.add");
    for _ in 0..2 {
        assert_eq!(check(&module, module.semantics()), Admission::Accepted);
    }
    assert_eq!(
        check(&module, compile("unreachable").semantics()),
        Admission::Pending
    );
    let undecided = compile("i32.const 1");
    assert_eq!(check(&undecided, undecided.semantics()), Admission::Pending);
}

#[test]
fn loops_traps_limits_and_bad_codes_never_admit() {
    for body in [
        "(loop br 0) unreachable",
        "unreachable",
        "i32.const 256 memory.grow drop i32.const 16777216 i32.load drop i32.const 2",
        "i32.const 3",
        "i32.const 0",
    ] {
        let module = compile(body);
        assert!(
            matches!(check(&module, module.semantics()), Admission::Rejected(_)),
            "{body}"
        );
    }
    for body in [
        r#"(import "env" "clock" (func))"#,
        "(memory 1)",
        "(memory 1 257)",
        "(func f32.const 0 f32.sqrt drop)",
    ] {
        let bytes = wat::parse_str(format!(
            r#"(module {body} (func (export "cbcl_run") (result i32) i32.const 2))"#
        ))
        .unwrap();
        assert!(LanguageModule::new(&bytes).is_err());
    }
}
