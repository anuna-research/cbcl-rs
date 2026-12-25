//! Inspect real pinned packages, including one written directly in Wasm.
use cbcl_core::{dialect::Dialect, sexpr::SExpr, state::Act, store::ThreadId};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_verifier, Admission},
};
use cbcl_spindle::module;
use cbcl_witness_wasm::{InspectionError::*, LanguageModule, Trap as VmTrap};

const MINT: Option<&str> = Some("mint");
const TREASURY: &str = include_str!("../examples/treasury.cbcl");

fn install(src: &str) -> Dialect {
    parse_and_install_dialect(&parse(src).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn dialect(lang: &str, pin: &str, forms: &str, shape: &str, cast: bool) -> Dialect {
    let endpoints = if cast { ":from author :to reader" } else { "" };
    let target = if cast { "cast" } else { "mint" };
    let roles = if cast { "(roles (author reader))" } else { "" };
    install(&format!(
        r#"(define treasury (cbcl) @council
      {roles}
      (extend mint (to amount) {endpoints} (tell to :amount amount))
      (protocol (then begin mint))
      {shape}
      (witness {target} (lang {lang} :pin "{pin}" {forms})))"#
    ))
}

fn admit(d: &Dialect, m: &LanguageModule) -> Admission {
    let raw = "(signed @alice (lang treasury (mint @room :amount 9 :thread t :caused-by begin :witness ())))";
    let act = Act::from_message(parse_message(&parse(raw).unwrap()).unwrap(), "@alice").unwrap();
    admit_with_verifier(d, &ThreadId("t".into()), &[], &act, m)
}

#[test]
fn tools_select_the_signed_target_and_never_admit() {
    let m = module();
    let d = install(TREASURY);
    let inspect = |s| m.inspect(&d, MINT, &parse(s).unwrap());
    let help = inspect("(lang spindle (describe may))").unwrap();
    assert_eq!(help, m.describe(&d, MINT, Some("may")).unwrap());
    assert!(help.to_string().contains("permission"));
    assert!(help.to_string().contains(m.semantics()));
    assert_eq!(
        inspect("(lang spindle (check))").unwrap().to_string(),
        "(ok)"
    );
    assert_eq!(m.check(&d, None), Err(MissingTarget));
    assert_eq!(m.describe(&d, Some("other"), None), Err(MissingTarget));
    let other = install(&TREASURY.replace(m.semantics(), &format!("f1220{}", "0".repeat(64))));
    assert_eq!(m.check(&other, MINT), Err(PinMismatch));
    assert_eq!(m.describe(&other, MINT, None), Err(PinMismatch));
    for bad in [
        "(lang spindle (verify ok))",
        "(lang spindle (check :signer @mallory))",
        "(lang spindle (describe nope))",
        "(lang other (describe))",
        "(lang spindle (describe may) (check))",
    ] {
        assert!(matches!(inspect(bad), Err(Diagnostic(_))), "{bad}");
    }
    for form in [
        "(describe)",
        "(check)",
        "(verify)",
        "(verify (given (ok ?v)) (ok ?signer))",
    ] {
        let bad = dialect("spindle", m.semantics(), form, "", false);
        assert!(matches!(m.check(&bad, MINT), Err(Diagnostic(_))));
        assert!(matches!(admit(&bad, m), Admission::Rejected(_)));
    }
}

#[test]
fn check_explains_type_errors_but_cannot_predict_a_live_verdict() {
    let m = module();
    let policy = "(verify (predicate ok ((n string))) (given (ok \"9\")) (ok ?amount))";
    let explicit = dialect(
        "spindle",
        m.semantics(),
        policy,
        "(shape mint (require :amount integer))",
        false,
    );
    let Err(Diagnostic(msg)) = m.check(&explicit, MINT) else {
        panic!("type mismatch")
    };
    assert!(msg.contains("?amount") && msg.contains("integer"), "{msg}");
    let open = dialect("spindle", m.semantics(), policy, "", false);
    m.check(&open, MINT).unwrap();
    assert!(matches!(admit(&open, m), Admission::Rejected(_)));
    let cycle = dialect(
        "spindle",
        m.semantics(),
        "(verify (given a) (normally r a b) (normally s a c) (prefer r s) (prefer s r) b)",
        "",
        false,
    );
    assert!(matches!(m.check(&cycle,MINT), Err(Diagnostic(msg)) if msg.contains("cyclic")));
    assert_eq!(
        m.describe(&cycle, MINT, None),
        m.describe(&open, MINT, None)
    );
}

// A guest in an unrelated language. It uses no Spindle code or Rust ABI helpers.
// cbcl_check returns postcard Ok(()) at offset 0. A write there cannot affect
// the next call's fresh store. cbcl_run returns an invalid verification verdict.
fn foreign(exports: &str) -> (LanguageModule, Dialect) {
    let bytes = wat::parse_str(format!(
        r#"(module
        (memory (export "memory") 1 256)
        (func (export "cbcl_buffer") (param i32) (result i32) i32.const 128)
        (func (export "cbcl_run") (result i32) i32.const 0 i32.load8_u)
        {exports})"#
    ))
    .unwrap();
    let m = LanguageModule::new(&bytes).unwrap();
    let d = dialect("other", m.semantics(), "(anything)", "", false);
    (m, d)
}

#[test]
fn optional_exports_are_portable_metered_and_isolated() {
    let (m, d) = foreign("");
    assert_eq!(m.describe(&d, MINT, None), Err(Unsupported));
    assert_eq!(m.check(&d, MINT), Err(Unsupported));
    assert!(matches!(admit(&d, &m), Admission::Rejected(_)));
    let (m, d) = foreign(
        r#"
        (data (i32.const 16) "\00\01\02ok\03yes")
        (func (export "cbcl_describe") (result i64) i64.const 38654705680)
        (func (export "cbcl_check") (result i64)
            i32.const 0 i32.const 2 i32.store8 i64.const 4294967297)"#,
    );
    assert!(m
        .describe(&d, MINT, None)
        .unwrap()
        .to_string()
        .contains("(ok \"yes\")"));
    assert_eq!(m.check(&d, MINT), Ok(()));
    assert!(matches!(admit(&d, &m), Admission::Rejected(_)));
    for body in [
        "i64.const 0",
        "i64.const 8589934591",
        "i64.const 8589934592",
        "i64.const 70373039144960",
    ] {
        let (m, d) = foreign(&format!(
            r#"(func (export "cbcl_check") (result i64) {body})"#
        ));
        assert_eq!(m.check(&d, MINT), Err(MalformedReply));
    }
    let (m, d) = foreign(r#"(func (export "cbcl_describe") (result i64) (loop br 0) unreachable)"#);
    assert!(matches!(
        m.describe(&d, MINT, None),
        Err(Trap(VmTrap::FuelExhausted(_)))
    ));
    assert_eq!(m.check(&d, MINT), Err(Unsupported));
}

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn inspection_matches_live_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessEntriesOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .expect("run Lean entry point oracle");
    let rows = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{rows}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let d = install(TREASURY);
    let m = module();
    let SExpr::List(catalogue) = m.describe(&d, MINT, None).unwrap() else {
        panic!("catalogue")
    };
    let mut seen = std::collections::BTreeSet::new();
    for row in rows.lines() {
        assert!(seen.insert(row), "{row}");
        match row.split('\t').collect::<Vec<_>>()[..] {
            ["describe", topic, count] => {
                let result = m.describe(&d, MINT, Some(topic));
                let entries = catalogue[4..]
                    .iter()
                    .filter(|v| matches!(v,SExpr::List(xs) if xs[0].is_symbol(topic)))
                    .collect::<Vec<_>>();
                assert_eq!(entries.len().to_string(), count, "{row}");
                match result {
                    Ok(SExpr::List(one)) => {
                        assert_eq!(one[..4], catalogue[..4]);
                        assert_eq!(one[4..].iter().collect::<Vec<_>>(), entries);
                    }
                    Err(Diagnostic(_)) if count == "0" => (),
                    other => panic!("{row}: {other:?}"),
                }
            }
            ["check", scope, slot, sort, shape, ok] => {
                let cast = scope == "cast";
                let shape = if shape == "-" {
                    String::new()
                } else {
                    format!("(shape mint (require :amount {shape}))")
                };
                let forms = format!("(verify (predicate ok ((x {sort}))) (ok {slot}))");
                let d = dialect("spindle", m.semantics(), &forms, &shape, cast);
                let result = m.check(&d, if cast { None } else { MINT });
                assert!(
                    matches!(result, Ok(()) | Err(Diagnostic(_))),
                    "{row}: {result:?}"
                );
                assert_eq!(result.is_ok(), ok == "true", "{row}: {result:?}");
            }
            _ => panic!("unexpected Lean row {row}"),
        }
    }
    assert_eq!(catalogue.len(), 4 + 16);
    assert_eq!(seen.len(), 17 + 8 * (12 + 2 * 6));
}
