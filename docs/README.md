# CBCL documentation

[CBCL quick start](guide/quick-start.md)

Start with [What is CBCL?](guide/concepts.md) for the concepts behind messages, threads, authority and derived state. [Write a poll dialect](guide/dialects.md) and build a receiver in [JavaScript](guide/js-host.md) or [Rust](guide/rust-host.md) to follow a conversation end to end.

Install your first dialect in [JavaScript](guide/javascript.md) or [Rust](guide/rust.md). Then [count a vote](guide/poll.md), trace [how a thread becomes state](guide/model.md), or [inspect messages at the terminal](guide/cli.md).

To browse the themed guide locally, install zetl (tested with 0.9.3), run `make user-docs` from the repository root, and open `target/cbcl-docs/index.html`. The Markdown sources and custom theme live in `docs/guide/`.

The guide URL includes the release number, for example `v0.3.1/quick-start/index.html`. The site root and `latest/` open the highest stable release in the build directory. Select the version number in the guide header to open the release list.

Keep the complete `cbcl-docs/` directory between deployments. To add a release, check out the revision that contains its guide and run `make user-docs TARGET_DIR=/absolute/path/to/output`. Use the same output directory for each release. Run one build at a time. Each build replaces the guide for its own version and keeps the other versions. Deploy the complete directory after the build succeeds.


## Check the examples

Run `cargo test --locked -p cbcl-doc-tests` from the workspace root. Rustdoc compiles the Rust snippets. The integration test installs the documented dialects, checks fragments in their enclosing dialects, runs witness inspection against the pinned packages and checks shell syntax and JSON. The [witness reference](reference/witnesses.md#verifier-function-parameters) lists the context parameters that the verifier receives.

After building the [JavaScript SDK](../js/README.md#development), run `npm run test:docs` in `js/` for the Node and TypeScript examples. Run `npm run test:package` with Chromium installed for the browser example.

## Tutorials and reference

[Open a lunch poll and count a vote](tutorials/lunch-vote.md) walks through editing a dialect, verifying it, admitting a vote and inspecting the tally.

| I want to… | Start here |
|---|---|
| Author a dialect | Use the [CBCL language reference](guide/language.md) and [annotated dialects](guide/examples.md). Consult the [language grammar](cbcl-grammar.abnf) for syntax and the [state language reference](reference/state-language.md) for rule arguments and results. The [example dialects](../dialects/) are executable inputs. |
| Require evidence for a cast or act | The [witness reference](reference/witnesses.md) shows how to [inspect a verifier](reference/witnesses.md#language-entry-points), check credentials and computation receipts, replay signed evidence and [verify the formal guarantees](reference/witnesses.md#machine-checked-guarantees). |
| Implement CBCL in another language | Start with the [ABNF](cbcl-grammar.abnf), [protocol semantics](../IETF/draft-oconnor-cbcl.md), [canonical encoding and identity](reference/canonical-encoding.md), and [conformance vectors](../test-vectors/). |
| Use CBCL from an application | The [JS/TypeScript guide](../js/README.md) covers authoring, file round trips, intents and state. Other hosts have [WASM](../crates/cbcl-wasm/README.md), [C](../crates/cbcl-ffi/README.md) and [Erlang](../crates/cbcl-erl/README.md) binding guides. |
| Understand how a message becomes state | Follow the [protocol model](concepts/protocol-model.md) from recognition through admission to derived state. Use [roles and casts](concepts/role-cast.md) for sender authority and [HLC registers](concepts/hlc-registers.md) for competing writes. |
| Implement a resource-aware host | The [worked coin example](concepts/example-coin.md) traces rights, transfers and rejection. Consult the [quorum runtime reference](reference/quorum-runtime.md) and [checkpoint guide](../crates/cbcl-checkpoint/README.md) for host operations. |
| Check a guarantee | The [Lean proof guide](../lean-cbcl/README.md) identifies the theorem, its assumptions and its scope. The [state-kernel oracle guide](state-kernel-oracle.md) shows how to compare model and implementation. |
| Build or contribute | The [development instructions](../README.md#development) cover local checks and releases. The [changelog](../CHANGELOG.md) records shipped changes and migrations. |

## Which source answers which question?

For behavior in a released version, consult that version’s reference, examples and [conformance vectors](../test-vectors/). For a feature’s intended contract, read its [specification](../specs/) and check the status and version at the top. The [IETF draft guide](../IETF/README.md) identifies historical examples and the draft’s relationship to the current implementation.

Two specification documents carry the identifier SPEC-035. Cite [SPEC-035 register semantics](../specs/SPEC-035-register-semantics.md) for HLC arbitration, and [SPEC-035 cached state checkpoints](../specs/SPEC-035-cached-state-checkpoints.md) for certified continuation.
