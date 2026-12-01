# Quick start

Select the instructions for your language. Each example runs locally with CBCL 0.3.1.

## JavaScript: run a lunch poll

Use Node.js 22.6 or higher and npm. Run these commands in a new directory.

```sh
npm init -y
npm install --save-exact @anuna/cbcl@0.3.1
```

Run the poll:

```sh
node node_modules/@anuna/cbcl/examples/lunch-vote.mjs
```

Expected output

```text
Verified lunch-vote
Soup rejected: outside the proposed options
Tally: {"Sushi":1}
```

The proposal gives two choices, Sushi and Pizza. Bob votes for Sushi. He then tries to vote for Soup. The runtime refuses the second choice because it is absent from the proposal. The tally has one vote.

## Rust: install a dialect

Use Cargo to make a Rust application. Run these commands from the directory for your projects.

```sh
cargo new cbcl-greeting
cd cbcl-greeting
cargo add 'cbcl-core@=0.3.1' 'cbcl-parser@=0.3.1'
```

The `cbcl-parser` crate reads CBCL text. The `cbcl-core` crate supplies the dialect registry. Replace the contents of `src/main.rs` with this program.

```rust
use cbcl_core::dialect::DialectRegistry;
use cbcl_parser::{parse, parse_dialect};

fn main() {
    let source = r#"(define greeting (cbcl) @alice
        (extend greet (to) (tell to "Hello")))"#;
    let expr = parse(source).expect("read the expression");
    let dialect = parse_dialect(&expr).expect("read the dialect");
    let mut registry = DialectRegistry::new();
    registry.install(dialect).expect("install the dialect");
    println!("Installed greeting");
}
```

Run the application.

```sh
cargo run --quiet
```

Expected output

```text
Installed greeting
```

## Next steps

- To test the rules for a poll, see [[poll|Count a vote]].
- To install your own dialect, use [[javascript|JavaScript]] or [[rust|Rust]].
- To see the message that opens the poll, read [[syntax|Text and values]].
