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

## Admit a message with a witness

The poll above uses ordinary admission. For dialects with [[witnesses|witnesses]], use matching revisions of the core, parser and policy crates from the repository workspace.

The core monitor checks the signed scope and attachment. Without a verifier, a well-formed request that needs a witness stays pending. Choose the verifier when you construct the monitor.

- Use `cbcl_witness::AdmissionMonitor::new` for the built-in rules.
- For pinned language adapters, enable `cbcl-witness/wasm` and use `cbcl_witness::AdmissionMonitor::with_profiles`.
- For an agreed custom interpreter, use `cbcl_core::admission::AdmissionMonitor::with_verifier`. The host must ensure the interpreter implements the agreed semantics.

Keep the authenticated message and the dependencies it cites. When a referenced object arrives, call `provide_evidence` on the reference monitor, then `drain_ready`. See [[diagnostics|Diagnose a missing vote]] for other causes of a pending result.
