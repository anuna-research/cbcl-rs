# Spindle witnesses

Run `cargo run --locked -p cbcl-spindle --example mint` from the workspace root.
The [treasury dialect](examples/treasury.cbcl) defines the rules and final query
in one pinned language block.

```cbcl
(query (may (mint ?signer ?recipient ?amount ?thread)))
```

For Alice's `(mint @room :amount 9 :thread t :caused-by begin :witness ())`,
every participant asks whether `(may (mint @alice @room 9 "t"))` holds.
Each participant needs the authenticated act, the dialect and the exact Wasm
package. If the package is missing, the act stays pending until replay.

Only query variables read the request. Rule variables are local to each rule.
`?signer` is available for cast and act checks. Acts also supply `?recipient`
for a single recipient, `?thread` as a string, and `?name` for an application
field `:name`. Use `?field.recipient` for the field `:recipient`. Values retain
their CBCL scalar types. Missing or ill-typed bindings invalidate the check.

The [verdict table](src/decision.table) maps modal conclusions to the three
CBCL verdicts. Run the following from the workspace root to check the upstream
Lean closure and compare the Wasm module with the live Lean binding model.

```sh
scripts/check-spindle-bridge.sh
cargo test --locked -p cbcl-spindle -- --include-ignored
```

See [witnesses](../../docs/reference/witnesses.md#spindle) for supported types,
resource bounds, package versioning and proof assumptions.
