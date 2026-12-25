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

Both builds translate `(witness pay (permit (context act signer) :amount))`
to the same signed declaration. The default `witness` feature also checks
the reference policy language during installation. With that feature
disabled, core still checks the signed scopes and envelopes. Guarded acts stay pending without an interpreter. Use
`state_exports::admit_with_verifier` to supply the agreed verifier.

[API reference](https://docs.rs/cbcl-parser) · [CBCL project](https://github.com/anuna-research/cbcl-rs)
