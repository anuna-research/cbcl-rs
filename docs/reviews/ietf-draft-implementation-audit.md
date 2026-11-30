# IETF draft interoperability audit

Compared the [draft Markdown source](../../IETF/draft-oconnor-cbcl.md) and Rust implementation at `23c4133`. Elephant derived `+d draft-diverges` from paired draft requirements and Rust observations. A single counterexample suffices to rule out exact agreement. The following findings are scoped to the named interfaces.

| Finding | Draft | Observed in Rust |
|---|---|---|
| Message address | Content Addresses gives `sha256:51ab…7a05` for `(tell "hi")`. | `typed_root` returns `f122051ab48a6af30fb4e0023222c4bc90d788c0748a34faac9b7609eaaf844ad7a05`. The digest and both thread-opening sibling digests and sides agree. |
| Dialect self-address | State Rules specifies `sha256-` as the self-address prefix. | `dialect_name` emits `f1220` followed by the empty-name body digest. |
| Role pin | The role section illustrates a quoted `sha256:` pin. Implementation Status also claims string pins cannot be received. | With a complete 64-digit digest, `parse_dialect_pin` rejects the draft prefix and accepts a quoted `f1220` pin. |
| Payload order | Content Addresses says the payload retains remaining parameter order. | `(tell () :z 1 :a 2)` reconstructs as `(tell () :a 2 :z 1)`. Keyword pairs are sorted within pair slots before hashing. |
| R2 integer range | R2 requires rejection of a declared depth outside 1–64. | `parse_and_install_dialect` installs a definition declaring `max-depth 4294967297`. Conversion from i64 to u32 yields 1 before the limit check. |
| Signature verification order | R4 requires signature verification before every other safety check. | Source inspection of `DialectRegistry::install_with_signer` shows that contract and safety checks, including R6, precede `check_r4`. This is an ordering finding. |
| Boolean delimiter | Tokenization requires a delimiter or EOF after `#t`. | The message reader accepts `(tell #true)` and reconstructs `(tell #t rue)`. Using a list exposes the behavior without a top-level trailing-input error. |
| Public recognizer parity | Conformance requires the library and wire recognizers to agree. | The public core `SExpr::from_str` accepts `a&b` as one symbol. The wire parser rejects it. The draft already acknowledges this and the boolean discrepancy. |
| Role example | The Roles section illustrates a signed, cast-bearing root with an inner `(open-auction ...)`. | Strict message recognition rejects the exact example because the custom performative lacks an enclosing `lang`. Its signature contents are immaterial at that stage. |
| Unknown resource key | The embedded ABNF permits only two names. The R2 prose says to ignore unrecognized keys. | Rust installs a dialect containing `(:resource-requirements ((future-limit 3)))`, agreeing with the prose. The draft's `dialect-definition` production rejects it. |
| Whitespace in dialect lists | The embedded `dialect-definition` production requires the head immediately after the opening parenthesis. | Rust installs `( define d (cbcl) @a )`. The draft's layer-1 recognizer permits the spaces but its layer-3 ABNF rejects this source directly. |

## Reconciliation of the eleven findings

The revised draft specifies current multihash spelling, keyword-pair ordering,
signed installation order, boolean consumption, wire-reader scope, and the
role invocation within `lang`. Its embedded ABNF admits whitespace inside
lists and unrecognized resource entries. The escrow trace carries recomputed
predecessor addresses. Rust now checks integer bounds before narrowing to
u32, preserving Lean's natural-number R2 predicate.

A second Elephant theory derived `+d reconciled` from eleven checked findings.
The checks loaded the five revised ABNF blocks together, ran the examples
through the revised Rust parser and registry, compared the Merkle root and
opening, and inspected R4 ordering in the signed installation path. Lean
checked the maximum legal bounds and rejection of 4294967297, whole-token
classification of `#true`, and the pin carrier theorem. The Rust wire parser
and the Lean token model still have different lexical scopes, which the draft
now describes explicitly. This verdict applies to the eleven findings above.

## Original checks and coverage

- Loaded the five ABNF blocks together and checked rule resolution. Used the embedded draft grammar for the syntax comparisons.
- Checked 31 message examples with strict message recognition, seven snippets at S-expression level, and four complete dialect definitions at installation (extracting the definition from `meta` where appropriate). Thirty of the 31 messages parsed and all four definitions installed. Parsing a transcript checks its structure only. Illustrative placeholders such as the abbreviated role pin were excluded from the literal wire tests.
- Expanded the logistics and planning invocations and compared the resulting trees with the draft's outputs. Both matched. All eight examples in the canonical-octet table matched byte for byte.
- Ran the Rust parser differential suite (21 passing tests) and the working tree's canonical-encoding reference suite (3 passing tests).
- The focused comparisons establish divergence. They do not certify all R5–R7, state, quorum, privacy, transport, or host-policy requirements.

The executable comparisons used Rust's parser, registry, canonical encoder, template expander and typed-address functions. Elephant recorded observations as facts and derived divergences from conflicting verdicts or values. For example, the expected rejection and observed acceptance of the boolean-delimiter case jointly imply `diverges(boolean-delimiter)`, which implies `draft-diverges`.

[Wire reader](../../crates/cbcl-parser/src/parser.rs) · [Resource declaration parser](../../crates/cbcl-parser/src/dialect_parser.rs) · [Registry checks](../../crates/cbcl-core/src/dialect.rs) · [Message projection](../../crates/cbcl-core/src/message.rs) · [Typed root and openings](../../crates/cbcl-core/src/typed_addr.rs) · [Role pins](../../crates/cbcl-core/src/role.rs)
