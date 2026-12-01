# Admit and fold a thread in Rust

Use the parser crate’s state operations when a Rust host receives CBCL wire text. This example constructs one vote, observes it arriving before its parent, and folds the history after both acts pass admission.

Start in the Cargo project from [[rust|Install a dialect in Rust]]. Save [[dialects|the poll dialect]] as `lunch-vote.cbcl` beside `Cargo.toml`. Run `cargo add serde_json@1` to read verdicts and state by field. Put these two blocks in `src/main.rs`.

## Build the sender’s intent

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
```

Each record pairs the host-authenticated signer with the complete message. The sender already knows the opener, so it can construct a vote citing it. These frames interpolate fixed fixture data and canonical output. For application-supplied strings, build S-expression values and serialize them with `cbcl_core::serializer::serialize` so field values retain their type and quoting.

## Admit at the receiver

```rust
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

Run `cargo run`. The three assertions check delivery order and the program prints `{"Sushi":1}`. The first verdict told the receiver to keep the candidate while waiting for its predecessor. Once Alice’s opener was accepted, the receiver could retry exactly the same vote text.

## Handle the two result channels

`admit_str` returns a Rust error for an unreadable frame or a dialect that fails installation. A successfully evaluated frame returns JSON. Inspect its verdict before adding the candidate to the history you pass to `fold_str`. For a rejected candidate, retain the reason alongside its address when diagnosing a failed delivery. For a pending candidate, record which predecessor is missing and retry when it arrives.

The native fold takes the accepted history supplied by its caller. The [[js-host|JavaScript runtime]] also offers an inbox-level read that performs admission over received records for you.
