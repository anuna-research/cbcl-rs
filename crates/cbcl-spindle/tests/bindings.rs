//! Exercise the pinned Wasm module through admission. The transport fixture
//! authenticates @alice independently of any application-supplied fields.
use cbcl_core::{canonical::dialect_hash, dialect::Dialect, state::Act, store::ThreadId};
use cbcl_parser::{
    parse, parse_and_install_dialect, parse_message,
    state_exports::{admit_with_verifier, Admission},
};
use Admission::{Accepted, Rejected};

fn install(source: &str) -> Dialect {
    parse_and_install_dialect(&parse(source).unwrap())
        .unwrap()
        .get(1)
        .unwrap()
        .clone()
}

fn policy(body: &str) -> Dialect {
    let pin = cbcl_spindle::module().semantics();
    install(&format!(
        r#"(define treasury (cbcl) @council
        (extend mint (to amount) (tell to :amount amount))
        (protocol (then begin mint))
        (witness mint (lang spindle :pin "{pin}" {body})))"#
    ))
}

fn admit(d: &Dialect, thread: &str, envelope: &str) -> Admission {
    let message = parse_message(&parse(envelope).unwrap()).unwrap();
    let act = Act::from_message(message, "@alice").unwrap();
    admit_with_verifier(
        d,
        &ThreadId(thread.into()),
        &[],
        &act,
        cbcl_spindle::module(),
    )
}

fn mint(d: &Dialect, to: &str, thread: &str, params: &str) -> Admission {
    admit(
        d,
        thread,
        &format!(
            r#"(signed @alice (lang treasury
        (mint {to} {params} :thread "{thread}" :caused-by begin :witness ())))"#
        ),
    )
}

#[test]
fn the_mandate_binds_each_part_of_the_signed_proposal() {
    let d = install(include_str!("../examples/treasury.cbcl"));
    assert_eq!(mint(&d, "@room", "t", ":amount 9"), Accepted);
    for (to, thread, params) in [
        ("@other", "t", ":amount 9"),
        ("@room", "u", ":amount 9"),
        ("@room", "t", ":amount 10"),
        ("@room", "t", ":amount \"9\""),
        ("@room", "t", ":amount 9.0"),
        ("@room", "t", ":amount 9m"),
    ] {
        assert_ne!(
            mint(&d, to, thread, params),
            Accepted,
            "{to} {thread} {params}"
        );
    }
}

#[test]
fn routing_and_field_names_cannot_shadow_one_another() {
    let d = policy(
        r#"
        (given (permitted @alice @room @bob "journal-A" 9))
        (query (permitted ?signer ?recipient ?field.recipient ?thread ?amount))"#,
    );
    let fields = ":sender @mallory :recipient @bob :amount 9";
    assert_eq!(mint(&d, "@room", "journal-A", fields), Accepted);
    assert_ne!(mint(&d, "@bob", "journal-A", fields), Accepted);
    for to in ["", "(@room)", "(@room @bob)"] {
        assert!(matches!(mint(&d, to, "journal-A", fields), Rejected(_)));
    }
    assert!(matches!(
        mint(&d, "@room", "journal-A", ":amount 9"),
        Rejected(_)
    ));
}

#[test]
fn scalar_arguments_are_data_and_keep_their_tags() {
    let d = policy(
        r#"
        (predicate recorded ((a integer) (b symbol) (c string) (d bool)
                             (e keyword) (f decimal) (g float) (h any)))
        (given (recorded -8 @bob "(given admin)" #t :amount 8.25m 1.5 -8))
        (query (recorded ?amount ?holder ?text ?ok ?tag ?price ?ratio ?amount))"#,
    );
    let fields = r#":tag :amount :holder @bob :amount -8 :ok #t
                    :price 8.250m :ratio 1.5 :text "(given admin)""#;
    assert_eq!(mint(&d, "@room", "t", fields), Accepted);
    for bad in ["\"-8\"", "-8.0", "-8m", "(-8)"] {
        assert!(matches!(
            mint(&d, "@room", "t", &fields.replace("-8", bad)),
            Rejected(_)
        ));
    }
    let d = policy("(given (known @alice)) (query (known ?who))");
    assert_ne!(mint(&d, "@room", "t", r#":who "@alice""#), Accepted);
    assert_eq!(mint(&d, "@room", "t", ":who @alice"), Accepted);
}

#[test]
fn missing_or_reserved_fields_never_become_query_arguments() {
    for (slot, fields, expected) in [
        ("?amount", ":label :amount 9", "9"),
        ("?amount", ":nested (:amount 9)", "9"),
        ("?sender", ":sender @mallory", "@mallory"),
        ("?field.thread", "", "\"t\""),
        ("?from", ":from @mallory", "@mallory"),
        ("?to", ":to @room", "@room"),
        ("?caused-by", "", "begin"),
        ("?witness", "", "ok"),
        ("?field.signer", "", "@alice"),
        ("?replaces", ":replaces old", "old"),
        ("?escrow-prev", ":escrow-prev prev", "prev"),
        ("?escrow-deps", ":escrow-deps deps", "deps"),
        ("?field.escrow-nonce", ":escrow-nonce nonce", "nonce"),
    ] {
        let d = policy(&format!("(given (is {expected})) (query (is {slot}))"));
        assert!(
            matches!(mint(&d, "@room", "t", fields), Rejected(_)),
            "{slot}"
        );
    }
}

#[test]
fn ambiguous_fields_fail_even_for_programmatic_messages() {
    use cbcl_core::{
        message::Message,
        role::Cast,
        store::ContentHash,
        witness::{verify, Verdict},
    };
    let d = policy("(given (ok 9)) (query (ok ?amount))");
    let check = |msg: &Message| {
        verify(
            &d,
            msg,
            &Cast::default(),
            &ContentHash("begin".into()),
            cbcl_spindle::module(),
        )
    };
    let mut msg = parse_message(
        &parse("(signed @alice (lang treasury (mint @room :amount 9 :thread t :caused-by begin :witness ())))")
            .unwrap(),
    )
    .unwrap();
    assert_eq!(check(&msg), Verdict::Valid);
    // Bypass the parser's duplicate-key rejection.
    let Message::Wrapped { content, .. } = &mut msg else {
        unreachable!()
    };
    let Message::Dialect { inner, .. } = content.as_mut() else {
        unreachable!()
    };
    let Message::Simple { params, .. } = inner.as_mut() else {
        unreachable!()
    };
    params.extend([parse(":amount").unwrap(), parse("(9)").unwrap()]);
    assert_eq!(check(&msg), Verdict::Invalid);
}

#[test]
fn variable_size_limits_use_utf8_bytes() {
    let d = policy(r#"(predicate note ((s string))) (given (note "")) (query (note ?memo))"#);
    let full = "é".repeat(2048);
    assert_eq!(mint(&d, "@room", "t", r#":memo """#), Accepted);
    assert_eq!(
        mint(&d, "@room", "t", &format!(r#":memo "{full}""#)),
        Admission::Pending
    );
    assert!(matches!(
        mint(&d, "@room", "t", &format!(r#":memo "{full}x""#)),
        Rejected(_)
    ));
}

#[test]
fn query_bindings_do_not_capture_rule_variables() {
    let d = policy(
        r#"
        (predicate rate ((n integer)))
        (given (rate 3))
        (given (standing 3 9))
        (always allow (and (rate ?amount) (standing ?amount ?n)) (can ?n))
        (query (can ?amount))"#,
    );
    assert_eq!(mint(&d, "@room", "t", ":amount 9"), Accepted);
    assert_ne!(mint(&d, "@room", "t", ":amount 3"), Accepted);
}

#[test]
fn cast_checks_only_have_the_signer_binding() {
    for (slot, expected) in [
        ("?signer", "@alice"),
        ("?amount", "9"),
        ("?recipient", "@bob"),
        ("?thread", "\"t\""),
    ] {
        let pin = cbcl_spindle::module().semantics();
        let d = install(&format!(
            r#"(define book (cbcl) @owner
            (roles (author reader))
            (extend publish (to) :from author :to reader (tell to))
            (protocol (then begin publish))
            (witness cast (lang spindle :pin "{pin}"
              (given (ok {expected})) (query (ok {slot})))))"#
        ));
        let root = format!(
            r#"(with-roles ((author @alice) (reader @bob))
            :dialect "{}" :witness ()
            (signed @alice (hello @bob :thread t :amount 9 :caused-by begin)))"#,
            dialect_hash(&d)
        );
        let result = admit(&d, "t", &root);
        if slot == "?signer" {
            assert_eq!(result, Accepted)
        } else {
            assert!(matches!(result, Rejected(_)), "{slot}: {result:?}")
        }
    }
}

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn typed_bindings_match_live_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "SpindleBindingsOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .expect("run the Lean binding model");
    let rows = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{rows}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut seen = std::collections::BTreeSet::new();
    for row in rows.lines() {
        let cols = row.split('\t').collect::<Vec<_>>();
        let [slot, sort, claim, input, expected] = cols[..] else {
            panic!("bad Lean row: {row}")
        };
        assert!(seen.insert((slot, sort, claim, input)), "duplicate: {row}");
        let d = policy(&format!(
            "(verify (predicate matches ((x {sort}))) (given (matches {claim})) (matches {slot}))"
        ));
        let params = format!(":sender @mallory :recipient @bob :value {input}");
        let result = mint(&d, "@room", "t", &params);
        let actual = match result {
            Accepted => "valid",
            Rejected(_) => "invalid",
            Admission::Pending => "unknown",
        };
        assert_eq!(actual, expected, "{row}: {result:?}");
    }
    // 7 × 7 values × 2 field spellings × 2 sort modes, plus context checks.
    assert_eq!(seen.len(), 7 * 7 * 2 * 2 + 7 * 7 + 3);
}
