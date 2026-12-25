# Changelog

Notable changes to CBCL are recorded here. Released versions follow repository
tags; changes after the latest tag remain under **Unreleased**. The project is
in pre-1.0 development, and compatibility changes are called out explicitly.

## Unreleased

### Added

- [Witnesses](docs/reference/witnesses.md) let a dialect require evidence
  for a cast or an act. Hosts can replay the reference rules, verify pinned
  Wasm adapters and read typed state from authenticated source threads.
- A [credential-gated review](docs/reference/witnesses.md#require-a-credential-for-each-review)
  uses the act signature as proof of possession of the credential subject
  key. Four offline vectors cover reuse, tampering and subject mismatch.
  The new Wasm v2 interface supplies the authenticated signer independently
  of the current participant. Existing v1 modules retain their pins.
- [Static coordination analysis](docs/reference/witnesses.md#static-coordination-analysis)
  reports the predecessor, evidence and quorum requirements of a dialect.
- [Lean proofs and Rust comparisons](docs/reference/witnesses.md#machine-checked-guarantees)
  cover admission, replay and the separation of the verifier from core.

### Changed

- `:signer` is reserved in simple messages, their shapes and witness rows.
  Use `(context act signer)` for authenticated identity. [Witness selectors](docs/reference/witnesses.md#selecting-act-data)
  exclude routing, evidence and compiler bookkeeping. The bundled Spindle
  and researcher Wasm modules have new pins.
- [Witness syntax](docs/reference/witnesses.md#migrating-draft-dialects)
  supports direct predicate and theory calls, flat verb targets,
  `(context act signer)`, keyword field selectors and explicit `:pin` and
  `:fuel` options. Equivalent declarations retain their signed encoding.
- [Rust migration](docs/reference/witnesses.md#migrating-rust-callers).
  Core checks the signed scope and proposal binding. Use `cbcl-witness`
  for the reference policy and enable its `wasm` feature for metered
  language adapters. Guarded requests stay pending without a verifier.
  Preserve the original modules for replay of previously signed dialects.

## [0.3.1] — 2026-12-01

### Added

- The published packages for `cbcl-core`, `cbcl-parser`, and `cbcl-cli` now include installation and usage guides.

## [0.3.0] — 2026-12-01

### Added

- The JavaScript SDK exposes flat types, preserves act fields without loss, and
  provides access to native state and checkpoint APIs.
- The JavaScript SDK's `@anuna/cbcl/view` module supports authoring and mounting
  dialect-bound views, importing and exporting view bundles, and generating
  dialect-specific TypeScript declarations. Hosts can scope browser capability
  grants for each mounted view.
- A Lean proof establishes the minimality of reusable predecessor-type evidence.

### Changed

- **Migration required:** the JavaScript SDK removed the chat composer APIs.
  Bind view intents to the object broker with `presentation.bindIntent`.
- Removed `verification-time` from dialect resource requirements. Signing form 8
  binds only depth and expansion size in the resources segment. Recompute
  dialect addresses and reissue signatures before exchanging dialects.
- Replaced the standalone EBNF grammar with an [ABNF grammar](docs/cbcl-grammar.abnf)
  aligned with the Rust parser. Updated the IETF draft to match the implementation
  and added tests for its worked examples and the
  [canonical encoding reference](docs/reference/canonical-encoding.md).

## [0.2.0] — 2026-11-13

### Added

- Bounded public Multikey payload recognition for Ed25519, X25519 and compressed
  P-256/P-384 keys, explicit Ed25519 identity conversion, and CLI inspection.
- Long-lived language-edition design and guidance for offline evidence, identity,
  resource portability, and historical trust boundaries.
- Finite binary64 float and exact arbitrary-precision decimal atoms, alongside
  signed 64-bit integers, with canonical serialization and binding support.
- Named declarative flat contracts: numeric ranges, RFC 9485 I-Regexp matching
  with Unicode 16.0.0 properties, scalar enumerations, string/list length bounds,
  intersections, and alternatives. Diagnostics identify failed constraints and
  nested field paths; resource exhaustion is reported separately.
- The Causal Lattice Observation Kernel (CLOK): lattice-based state interpretation,
  explicit snapshot, threshold, and causal-freeze reads, finite authored lattices,
  context observations, and composed native threshold conditions.
- The `cbcl-checkpoint` companion crate for member-certified cached state opening
  and continuation across all 16 native state rule heads.
- Lean proofs for typed state-kernel correctness, conditional strong eventual
  consistency, checkpoint continuation, and flat contract semantics, plus
  differential conformance and upstream I-Regexp fixtures. Proof boundaries are
  documented in the [Lean guide](lean-cbcl/README.md).
- Protocol-model, state-language, bounded-counter, and admission-model
  documentation and diagrams.
- Operational quasi-determinism proofs for concurrent threshold programs with
  partial delivery: finished runs agree on results and joint evidence, or both
  hold conflicting evidence.
- Role-model proofs of enabledness, deadlock freedom, and fair-run completion
  under realizable-work assumptions; enactability checkers and conflict
  attribution under a single-role choice condition. An executable Lean oracle
  compares protocol construction, acyclicity, and causal verification with Rust.
- Shared canonical message-audience accessors for WebAssembly, JavaScript/TypeScript,
  and Erlang/BEAM, including wrapper and envelope routing and a lax accessor for
  custom host control verbs.

### Changed

- **Migration required:** wire content addresses now use canonical SHA2-256
  multihashes in lowercase multibase base16 (`f1220…`). Legacy bare-hex addresses
  are rejected; persisted references and host integrations must migrate.
- **Migration required:** message keyword fields and recursive dialect shapes are
  canonicalized at public boundaries. Equivalent field orders now share canonical
  bytes and addresses; affected dialect self-addresses and signatures must be
  regenerated. See [SPEC-042](specs/SPEC-042-boundary-canonicalisation.md).
- Replaced the obsolete root Guile/Hoot WASM guide with a link to the Rust
  WebAssembly bindings documentation.
- **Migration required:** `number` now accepts integers, floats, and decimals.
  Use `integer` for declarations that must retain integer-only validation.
- **Migration required:** optional shape defaults use explicit `(default value)`
  syntax.
- **Migration required:** signing form 6 binds the `cbcl-flat-v1-unicode16`
  profile and local type definitions. Existing dialect signatures and
  self-addresses require explicit reissue. See
  [SPEC-040](specs/SPEC-040-numeric-and-refinement-types.md).
- **Migration required:** state role roots use sealed-root addresses; historical
  fixtures and executable coin examples have been migrated. See
  [SPEC-038](specs/SPEC-038-lvar-state-kernel.md).
- Documented and added regression coverage for variadic causal protocol chains:
  `(then begin one two three)` expands to adjacent causal edges.

### Fixed

- Resource depth and expansion arithmetic now refuses overflow consistently in
  debug and release builds.
- Message-audience accessors reject malformed wrapper bodies and trailing proof
  fields instead of routing partially parsed frames. The frame-room corpus records
  the stricter parser results separately from historical hub answers.
- Aligned verdict composition with strong Kleene three-valued logic.
- Restored the `no_std` build of `blame.rs` and added it to `make check`.

## [0.1.1] — 2026-11-04

First tagged release in this repository. This entry summarizes the capabilities
present at the tag rather than changes from an earlier tagged version.

### Added

- Rust parser and deterministic `no_std + alloc` core for extensible CBCL
  dialects, causal protocol verification, and content-addressed message stores.
- Role-aware multiparty protocols, endpoint projection, role-local verification,
  and evidence for selective disclosure and equivocation detection.
- State rules and consensus-free bounded counters with transferable escrow
  rights, plus `fold` and `intend` interfaces.
- CLI, WebAssembly, JavaScript/TypeScript, C FFI, and Erlang/BEAM interfaces.
- Lean formalization, conformance vectors, examples, and verification tooling.
- A release script that checks Rust and Lean, updates the workspace version,
  and pushes a release commit and annotated tag. It does not publish packages
  or binaries.

[Unreleased]: https://git.anuna.io/anuna-research/cbcl-rs/compare/v0.3.1...main
[0.3.1]: https://git.anuna.io/anuna-research/cbcl-rs/compare/v0.3.0...v0.3.1
[0.3.0]: https://git.anuna.io/anuna-research/cbcl-rs/compare/v0.2.0...v0.3.0
[0.2.0]: https://git.anuna.io/anuna-research/cbcl-rs/compare/v0.1.1...v0.2.0
[0.1.1]: https://git.anuna.io/anuna-research/cbcl-rs/releases/tag/v0.1.1
