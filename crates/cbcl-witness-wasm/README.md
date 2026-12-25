# cbcl-witness-wasm

The default build provides the v3 guest ABI. Use `witness_adapter!(run)` with a function taking `abi::Request` and returning `Verdict`. The guest receives an opaque policy, scope, authenticated signer, simple act, cast, challenge and one attachment.

Enable `runtime` on the verifying host. `LanguageModule::new` compiles preinstalled code. Its `Verifier` implementation checks the pin and runs a fresh metered instance per request. The pin commits to code, ABI and fuel. Authentication remains the host's responsibility.

See the [witness reference](../../docs/reference/witnesses.md#wasm-versioning) for limits and reproducible builds.
