# cbcl-parser

Parse Common Business Communication Language (CBCL) source text into Rust
values. Use `parse` to read an S-expression, `parse_message` to interpret it as
a message, or `run_pipeline` to validate a message against its context.

```sh
cargo add cbcl-parser
```

```rust
use cbcl_parser::{parse, parse_message};

let form = parse(r#"(tell @bob "hello")"#).unwrap();
let message = parse_message(&form).unwrap();
```

The parser checks `(witness target expression)`. A witness expression is a
pinned `lang` call or a nonempty `and` or `or` group. Each language body
remains typed data. Use `state_exports::admit_with_verifier` after
authenticating the envelope. An unresolved expression leaves the act pending.

[API reference](https://docs.rs/cbcl-parser) · [CBCL project](https://github.com/anuna-research/cbcl-rs)
