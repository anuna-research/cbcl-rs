# Researcher credentials

The [journal](examples/credentialed-review.cbcl) uses the act-scoped
`w3c-researcher-same-key-v1` verifier. Its pinned policy contains exactly one
`(verify (issuer "…") (at "…"))` call. The issuer is an Ed25519 `did:key`.
The eligibility instant is fixed in the signed dialect.

## Try Witness Lab in a browser

The [browser example](examples/witness_lab/lib.rs) signs a nomination and
a review with public test keys. A worker runs the Rust parser, admission
monitor and pinned Wasm verifiers on your device. Use test data only.

Install the `wasm32-unknown-unknown` Rust target and the `wasm-bindgen-cli`
version in the workspace lockfile. Set `WASM_BINDGEN` if the matching
executable is outside your PATH. From the workspace root, run the following
commands and open [the lab](http://127.0.0.1:8631/).

```sh
crates/cbcl-vc/examples/witness_lab/build.sh
python3 -m http.server 8631 --bind 127.0.0.1 --directory target/witness-lab
```

- Switch off **W3C credential**. The default review stays pending. Switch
  it back on to see the same signed review admitted. Compare the address,
  signatures and evidence in **Messages**.
- Select **Melbourne**. Spindle has no panel fact about it, so the result
  is unknown. In **Dialect**, change the outer `and` to `or` and apply.
  The new nomination pins the new dialect. A valid credential now suffices.
- Try an expired credential or select the second issuer. Expand each
  verification step to inspect the call, pin and any diagnostic.

The editor accepts one journal definition up to 16 KiB. Keep its header
unchanged and edit the `(witness review …)` clause. The demo supplies the same
credential to each same-key call. Each call checks its own declared issuer
and eligibility date. Reordering the two issuer alternatives changes which
check runs first. Either trusted issuer still qualifies. Other slots get `()`.
Only the bundled Spindle and same-key packages can run. A different
pin leaves that call unknown. Reloading clears the session.

## Inspect and replay

Run these commands from the workspace root.

```sh
cargo run --locked -p cbcl-vc --example credentialed_review -- '(lang w3c-researcher-same-key-v1 (describe))'
cargo run --locked -p cbcl-vc --example credentialed_review -- '(lang w3c-researcher-same-key-v1 (describe verify))'
cargo run --locked -p cbcl-vc --example credentialed_review -- '(lang w3c-researcher-same-key-v1 (check))'
cargo run --locked -p cbcl-vc --example credentialed_review
```

The example selects the `review` target and the exact module from the dialect.
`describe` reads only language metadata. `check` validates the policy and
declared field types without a credential. Only verification runs during
admission. The host authenticates the entire review, including the compact
issuer-signed `vc+jwt` attached as `:witness`.

The [same-key guest](guest/examples/same_key.rs) checks the issuer signature,
closed schema, accreditation and `validFrom ≤ at < validUntil`. The authenticated
`@<multibase>` signer must correspond to `credentialSubject.id` of
`did:key:<multibase>`. The string `:organisation` must match the credential.
All reviewers who can read the act can read the credential. This profile
performs no online revocation check.

## Accept either issuer

The [composed journal](examples/composed-review.cbcl) uses `and` to require
a Spindle panel decision and `or` to accept either of two credential issuers.
The [signed test](examples/credentialed_review/vectors.rs) checks that each
issuer receives only its own evidence. It also tests the result when one
of the two packages is unavailable.

```sh
cargo test --locked -p cbcl-vc --example credentialed_review composed_review
```

## Inspect the opening cast

The [peer review dialect](examples/peer-review.cbcl) calls
`w3c-researcher-jwt-v1` with `(verify (issuer …) (at …) (universities …))`.
The host supplies the [context parameters](../../docs/reference/witnesses.md#verifier-function-parameters).
The [guest](guest/src/lib.rs) checks the wallet presentations for the
author and two reviewers against the nomination challenge and requires
three distinct keys and three distinct eligible institutions.

```sh
cargo run --locked -p cbcl-vc --example peer_review -- '(lang w3c-researcher-jwt-v1 (describe context))'
cargo run --locked -p cbcl-vc --example peer_review -- '(lang w3c-researcher-jwt-v1 (describe verify))'
cargo run --locked -p cbcl-vc --example peer_review -- '(lang w3c-researcher-jwt-v1 (check))'
cargo test --locked -p cbcl-vc --test peer_review
```

## Reproduce the fixtures

The [golden vectors](vectors/credentialed-review.json) contain the package
pin, policy, inspection requests and replies, signed nomination, signed acts,
canonical signing inputs and expected outcomes. The deterministic signing
keys in the [generator](examples/credentialed_review/vectors.rs) are public
test fixtures. Never use them as application identities.

```sh
scripts/build-witness-modules.sh --check
(cd lean-cbcl && lake build LeanCbcl.CastCredential)
cargo test --locked -p cbcl-vc --example credentialed_review --test peer_review -- --include-ignored
```

After deliberately changing the fixture or pin, regenerate it with
`CBCL_WRITE_REVIEW_VECTOR=1 cargo test --locked -p cbcl-vc --example credentialed_review golden_vectors`.
Run the tests again without that environment variable to compare and replay
the checked-in data.

The [Lean model](../../lean-cbcl/LeanCbcl/SameKey.lean) starts from authenticated
and decoded inputs. The [Rust comparison](examples/credentialed_review/entries.rs)
executes the pinned Wasm guest, including JOSE and signature checks, on
concrete fixtures. See the [witness reference](../../docs/reference/witnesses.md#machine-checked-guarantees)
for the proof boundary.
