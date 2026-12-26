# cbcl-thread

Use a signed CBCL conversation as evidence for a cast or an act. The
[example](examples/registry.rs) creates two signed envelopes using a public
test key. It prints the source definition, receiving policy, exact nomination
address and complete evidence. The receiving transport supplies the authenticated
mint signer. The bundled verifier authenticates the source independently.

```sh
cargo run --locked -p cbcl-thread --example registry
```

## Choose a source

The receiving dialect pins the verifier and the source dialect. To select one
permanent source, use `(root "…")` with the full address of its sealed
`with-roles` nomination. A reusable receiving dialect can instead name a
string field and a trusted Ed25519 signer in `(root :registry (signed-by @…))`.
This form is act-only. The minter may select **any** matching registry that
authority nominated. To grant access through exactly one registry, pin its root.

Obtain the address with `cbcl_core::state::wire_address(&nomination)`.
The hash covers the complete nomination, including its role bindings, dialect
pin and thread name. A thread name alone cannot identify that object.

## Supply the evidence

Construct `cbcl_thread::transcript(definition, envelopes)` and attach the
returned S-expression under `:witness` before signing the receiving message.
Pass `cbcl_thread::module()` as the admission verifier or add it to
`cbcl_witness_wasm::Modules`. Each source signature covers the canonical
encoding of the whole message including wrappers and nested attachments.

```text
(transcript definition
  (nomination "base64url-signature")
  (act "base64url-signature")
  ...)
```

Supply a CBCL definition or installation chain. Put the sealed nomination
first. Remaining messages can arrive in any order. The verifier checks
unpadded base64url Ed25519 signatures against `@<multikey>` identities and
replays role-checked protocol steps in causal order. It derives state from
accepted acts. See the [language reference](../../docs/reference/witnesses.md#cbcl-threads)
for query semantics, limits and the historical scope of these claims.
