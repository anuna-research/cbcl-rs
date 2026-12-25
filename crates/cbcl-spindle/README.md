# Spindle witnesses

Try all three operations on the [treasury dialect](examples/treasury.cbcl)
from the workspace root.

```sh
cargo run --locked -p cbcl-spindle --example inspect -- '(lang spindle (describe may))'
cargo run --locked -p cbcl-spindle --example inspect -- '(lang spindle (check))'
cargo run --locked -p cbcl-spindle --example mint
```

The inspection example accepts an optional target and dialect file after
the expression. It defaults to `mint` in the treasury. The signed witness
supplies the language pin and policy. Use `(lang spindle (describe))` to
list all supported topics. `check` returns `(ok)` or a diagnostic. A successful
static check does not grant admission.

In the dialect, `verify` takes declarations followed by the goal. A minimal
example of the policy body is

```cbcl
(verify
  (given (may (mint @alice @room 9 "t")))
  (may (mint ?signer ?recipient ?amount ?thread)))
```

The full treasury adds accreditation, suspension and priority rules. The earlier
form of the policy ending in `(query literal)` is still supported.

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
