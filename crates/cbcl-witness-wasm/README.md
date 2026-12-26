# cbcl-witness-wasm

Any language that can target the v3 Wasm interface can implement a verifier.
The host authenticates the message and selects the exact package. Enable the
`runtime` feature to use `LanguageModule`. Core and parser do not load Wasm.

## Verifier function parameters

The [cast verifier](../cbcl-vc/guest/src/lib.rs) implements these Rust callbacks.

| Rust guest function | Parameters |
| --- | --- |
| `describe(ctx: &DescribeContext, topic: Option<&str>) -> Result<Description, String>` | The host sets `ctx.name` and `ctx.pin`. A caller can request one topic, for example `Some("verify")`. `None` requests the catalogue of topic and text pairs. |
| `check(ctx: &CheckContext, forms: &[SExpr]) -> Result<(), String>` | The host supplies `ctx.language` (name and pin), `ctx.dialect` (name), `ctx.target` (`None` for cast, `Some(verb)` for acts) and `ctx.fields` (known top-level field constraints). `forms` contains the signed expressions after the pin. |
| `verify(request: Request) -> Verdict` | The host supplies the policy and live inputs together. For these credential packages, `request.policy` contains exactly one `verify` call, the same expression that `check` inspects. |

Use `cbcl_witness_wasm::inspection::{DescribeContext, CheckContext, Description}`,
`cbcl_core::sexpr::SExpr`, `cbcl_witness_wasm::abi::Request` and
`cbcl_witness_wasm::Verdict`. The host checks the pin before creating the
verification request. See the [request fields](../../docs/reference/witnesses.md#verifier-function-parameters)
for the source of each input.

## Multiple packages

For a [composed witness](../../docs/reference/witnesses.md#combining-verifiers),
pass `Modules(&packages)` as the verifier, where `packages` contains references
to the installed modules. The host dispatches each call by exact pin. An
unavailable package returns `Unknown` for its own call. The core validates
the evidence structure, isolates the child value and combines the verdicts.
Each invocation has its own metered store. The guest ABI stays the same.

`LanguageModule::check` checks every matching pin on a target. `inspect`
also selects the requested language name. A successful check of one module
does not establish that other packages are present.

## Verification

The default build provides the [guest ABI](src/abi.rs). In a Rust guest,
`witness_adapter!(verify)` exports the existing `cbcl_buffer` and `cbcl_run`.
The verification function receives a typed `abi::Request` and returns a
`Verdict`. The request contains the language name, signed policy, scope,
authenticated signer, witness-free simple act, cast, challenge and evidence.
Only this path participates in admission. `cbcl_run() -> i32` returns 2 for
valid, 1 for unknown and 0 for invalid. Other codes fail closed.

A [recursive verifier](../cbcl-thread/guest/src/exports.rs) can export
`cbcl_run_pinned() -> i32` in place of `cbcl_run`. The host sends a Postcard
pair `(String, abi::Request)` containing the package’s validated pin and the
ordinary request. Nested calls can compare their requested pin to this value
without accepting an identity claim from the evidence. The pin derivation adds
the domain `cbcl_run_pinned-v1\0` before the fuel bytes. If both exports exist,
the standard v3 wire and pin take precedence. Existing package pins are unchanged.

## Optional inspection

`inspection_adapter!(describe, check)` in the same Rust module adds both
tooling exports. See the [Spindle functions](../cbcl-spindle/guest/src/inspection.rs)
and the [wire types](src/inspection.rs). An implementation in another language
can provide either export independently.

| Wasm export | Postcard input | Postcard reply |
| --- | --- | --- |
| `cbcl_describe` | `(DescribeContext, Option<String>)` | `Result<Vec<(String, String)>, String>` |
| `cbcl_check` | `(CheckContext, Vec<SExpr>)` | `Result<(), String>` |

- `DescribeContext` contains the language name and pin. Each output pair is
  a topic symbol and its description. The host builds a structured S-expression.
- `CheckContext` adds the dialect name, optional target verb (`None` for cast)
  and top-level field names paired with known CBCL type constraints. The
  second argument contains only the policy of that target. Neither operation
  receives a message, signer or evidence.

Each call starts in a fresh import-free instance with the verification fuel
and memory limits. The host calls `cbcl_buffer(len: i32) -> i32`, copies the
encoded input into the exported `memory` at that offset and invokes the chosen
zero-argument function. Inspection exports return an `i64` containing the
unsigned offset in the low 32 bits and byte count in the high 32 bits.
The host rejects empty, oversized (over 16 KiB), out-of-range or malformed
replies, including trailing bytes. All operations use Postcard 1.1.3.

Use `LanguageModule::describe`, `check` or `inspect` on a dialect and target.
The host verifies the signed pin before dispatch. A missing inspection export
returns `InspectionError::Unsupported`. The module can still verify acts.
The [independent Wasm fixture](../cbcl-spindle/tests/entries.rs) demonstrates
these exports without the Rust guest helpers.

See the [witness reference](../../docs/reference/witnesses.md#wasm-versioning)
for versioning, budgets and reproducible builds.
