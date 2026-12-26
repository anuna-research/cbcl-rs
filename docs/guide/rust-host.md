# Admit and fold a thread in Rust

This Rust receiver gets a vote before it gets the proposal. It checks each act. It calculates the tally after it accepts the two acts.

Start in the Cargo project from [[rust|Install a dialect in Rust]]. Save [[dialects|the poll dialect]] as `lunch-vote.cbcl` beside `Cargo.toml`. Run `cargo add serde_json@1` to read verdicts and state by field. Copy the complete receiver into `src/main.rs`.

## Complete receiver

```rust
use cbcl_parser::state_exports::{admit_str, fold_str, intend_str};
use serde_json::Value;

fn main() -> Result<(), String> {
    let dialect = include_str!("../lunch-vote.cbcl");
    let opener = r#"(lang lunch-vote (propose @team :question "Lunch?"
        :options ("Sushi" "Pizza") :caused-by begin :thread "friday" :from @alice))"#;
    let alice = format!("(@alice {opener})");
    let history = format!("(acts {alice})");
    let vote = intend_str(&format!(
        r#"(intend {dialect} friday {history} @bob vote
            (:choice "Sushi" :clock "hlc-0000000000000001-00000000"))"#
    ))?;
    let bob = format!("(@bob {vote})");

    let admit = |accepted: &str, candidate: &str| -> Result<String, String> {
        let frame = format!("(admit {dialect} friday {accepted} {candidate})");
        let json = admit_str(&frame)?;
        let result: Value = serde_json::from_str(&json).map_err(|e| e.to_string())?;
        Ok(result["verdict"].as_str().ok_or("missing verdict")?.to_owned())
    };
    assert_eq!(admit("(acts)", &bob)?, "pending");
    assert_eq!(admit("(acts)", &alice)?, "accepted");
    assert_eq!(admit(&history, &bob)?, "accepted");

    let json = fold_str(&format!("(fold {dialect} friday (acts {alice} {bob}))"))?;
    let state: Value = serde_json::from_str(&json).map_err(|e| e.to_string())?;
    println!("{}", state["tally"]);
    Ok(())
}
```

## Build the sender’s intent

Each record contains the authenticated signer and the complete message. The sender has the opener. It can make a vote that refers to the opener.

The example uses fixed text and canonical output to construct frames. For application input, construct S-expression values. Use `cbcl_core::serializer::serialize` to keep the correct types and quotation marks.

## Admit at the receiver

Run `cargo run`. The program checks three verdicts. It prints `{"Sushi":1}`. The first verdict is pending because the receiver does not have the predecessor. When the receiver accepts the opener, it can retry the same vote.

## Handle the two result channels

If a frame is unreadable or installation fails, `admit_str` returns a Rust error. For a valid frame, the function gives the admission verdict in JSON. Check the verdict before you add a record to the history for `fold_str`.

If the verdict is rejected, record the reason and the message address. In this poll, a pending vote needs its missing proposal. Retry the candidate when the predecessor arrives.

The native fold takes the accepted history supplied by its caller. The [[js-host|JavaScript runtime]] also offers a read operation that checks admission for the records in the inbox.

## Inspect a witness before receiving a message

`cbcl_core::witness::obligations(dialect)` lists the signed verifier dependencies by target. Use `None` for the opening cast or `Some("mint")` for the mint act. Each entry is an `Expression`. Call `leaves()` to enumerate its languages, exact pins and opaque policies in source order. Repeated pins can have different policies. The host supplies the verifier bytes. There is no automatic package download.

For the [[witnesses|treasury example]], use the `cbcl-rs` workspace. This helper uses the local `cbcl-spindle` and `cbcl-witness-wasm` crates with the `runtime` feature on `cbcl-witness-wasm`. Pass it the installed treasury `Dialect`.

```rust
fn inspect_mint(dialect: &cbcl_core::dialect::Dialect)
    -> Result<(), cbcl_witness_wasm::InspectionError>
{
    let module = cbcl_spindle::module();
    let target = Some("mint");
    let help = module.describe(dialect, target, Some("may"))?;
    println!("{help}");
    module.check(dialect, target)
}
```

The `cbcl-spindle` example `inspect` shows the equivalent S-expression interface. Each call selects the exact pin. Only `check` receives the policy and declared field types. Neither operation gets a message, signer, evidence or thread history.

For the journal, select `cbcl_vc::Researcher::module(cbcl_vc::SAME_KEY_PROFILE)` and `Some("review")`. Use `describe` with `Some("verify")` to read the credential requirements. `check` validates the issuer, date and policy against the installed dialect. The signed review supplies the actual credential at admission.

For the peer review cast, use `cbcl_vc::Researcher::module(cbcl_vc::PROFILE)` with target `None`. Ask for `Some("context")` to see the implicit inputs. The [[witnesses|witness reference]] lists the Rust parameters for all three verifier functions.

For the composed journal, check both packages. The second module checks the policies for both issuers. Use the same package list for admission.

```rust
use cbcl_witness_wasm::{InspectionError, LanguageModule};

fn journal_modules(dialect: &cbcl_core::dialect::Dialect)
    -> Result<[&'static LanguageModule; 2], InspectionError>
{
    let vc = cbcl_vc::Researcher::module(cbcl_vc::SAME_KEY_PROFILE)
        .expect("bundled journal verifier");
    let packages = [cbcl_spindle::module(), vc];
    for module in packages {
        module.check(dialect, Some("review"))?;
    }
    Ok(packages)
}
```

Construct `cbcl_witness_wasm::Modules(&packages)` from the returned array. Each verifier receives only its own evidence slot. To check that all dependencies are installed, compare the pins from `leaves()` with the available `LanguageModule::semantics()` values.

## Admit a message with a witness

For a [[witnesses|witness]] dialect, use `cbcl_core::admission::AdmissionMonitor::with_verifier` or `cbcl_parser::state_exports::admit_with_verifier`. Authenticate the entire envelope first. The default monitor leaves a well-formed obligation pending when it has no verifier.

Run `cargo run --locked -p cbcl-vc --example credentialed_review` from the workspace root to see a signed review pass the credential check.
