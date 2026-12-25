# Spindle witnesses

Run `cargo run --locked -p cbcl-spindle --example mint` from the workspace root. The [treasury](examples/treasury.cbcl) defines a local theory and a final `(query ...)` inside one pinned language block. Only the query can bind the authenticated `?signer`. Send `:witness ()` with the act.

The adapter grounds a bounded finite fragment and checks the modal conclusion with the pinned Spindle engine. The [verdict table](src/decision.table) distinguishes support, refutation, conflict and incomplete information. Run `scripts/check-spindle-bridge.sh` to compare the upstream Lean closure with the fixtures used by the Rust tests.

See [witnesses](../../docs/reference/witnesses.md#spindle) for the package and proof boundaries.
