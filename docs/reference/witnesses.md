# Witnesses

**Source build.** Run the examples from a checkout that includes `crates/cbcl-witness`. If your published packages predate witnesses, use the workspace versions of all CBCL crates.

An authenticated message identifies its author. Causal verification checks its predecessors. A witness establishes a dialect's additional claims about the cast or the act. The [grammar](../cbcl-grammar.abnf) and [canonical encoding](canonical-encoding.md) specify the surface forms and signed policy.

## Choosing a verifier

A dialect can require evidence for the cast or for an act. The protocol
owns the signed scope, the binding to the proposal and the effect of the
verdict on admission. An interpreter owns the meaning of the expression.

| Layer | Responsibilities |
| --- | --- |
| [cbcl-core](../../crates/cbcl-core/src/witness/mod.rs) | Check scope, envelope and signer identity, construct the challenge and require a valid verdict alongside ordinary admission |
| [cbcl-witness](../../crates/cbcl-witness/src/lib.rs) | Validate the reference policy language, resolve immutable evidence, evaluate rules, replay source threads, explain decisions and analyse coordination |
| [cbcl-witness-wasm](../../crates/cbcl-witness-wasm/src/lib.rs) | Supply the guest ABI and, with its `runtime` feature, the isolated metered executor |
| Host | Authenticate messages, choose the agreed verifier, acquire evidence, deliver missing dependencies and retain replay material |

Use `cbcl_core::admission::AdmissionMonitor::new` for plain protocols.
A plain message bypasses the interpreter. An invalid envelope fails before
dispatch. A well-formed message in a guarded dialect stays pending without
a verifier. This includes a dialect with only thread bindings. A missing
attachment required by the signed scope is a malformed envelope. A missing
object referenced by a present attachment can arrive later.

Use `cbcl_witness::AdmissionMonitor::new` to check built-in witness rules
and `with_profiles` for pinned guest languages. These delegate authentication,
queuing and accepted history to the core monitor. The reference policy
takes a fixed `Profiles` registry. Its registry interface only looks up
modules. The interpreter checks each semantics pin and enforces the budget.
Enable `cbcl-witness/wasm` for this execution path. The policy library with
its default features does not link a Wasm engine.

Both parser builds translate the source syntax to the signed forms.
The default `witness` feature also checks the grammar and validates the
reference language during installation. With default features disabled,
the parser relies on core for the signed scope and envelope checks.
These hosts can parse a dialect for forwarding.
They must validate the complete policy with the agreed interpreter before
relying on its semantics. Use `state_exports::admit_with_verifier` for
authenticated, role-free acts or for replay against accepted history.

### Supplying a different interpreter

Implement `cbcl_core::witness::Verifier` and supply it once through
`AdmissionMonitor::with_verifier`. The only method receives a prepared
`Request`. It contains the signed dialect, message, cast, root, signer,
witness-free act and scoped attachments. Use `request.obligations()` to
read the expressions for the whole dialect. The map uses `None` for the
cast and `Some(verb)` for each guarded act. Core has already checked the
scope names and rejected duplicate scopes. The interpreter checks the
expressions. Use `request.statement(scope)` for a proposal-bound challenge.

An implementation must check every applicable obligation, including
transitive thread dependencies, and return `Unknown` for unsupported
semantics or unavailable dependencies.
An ordinary rejection still wins over any witness result.

A custom verifier is trusted host code. The core cannot establish its
correctness, determinism, resource bounds or agreement with other hosts.
Participants must agree on the policy semantics and retain replay inputs.
A host callback that always answers `Valid` would defeat evidence checks.
Prefer a pinned language adapter inside the reference interpreter when
adding an evidence format. No executable code is taken from an act.

### Migrating Rust callers

| Previous API | Current API |
| --- | --- |
| `cbcl_core::witness::{Evidence, Profiles, explain}` | `cbcl_witness::{Evidence, Profiles, explain}` |
| `cbcl_core::admission::AdmissionMonitor::with_profiles` | `cbcl_witness::AdmissionMonitor::with_profiles` |
| `cbcl_core::threads::BoundThreads` | `cbcl_witness::threads::BoundThreads` |
| `cbcl_core::coordination` | `cbcl_witness::coordination` |
| `Authentication::witness_inputs` | `Authentication::witness_verifier` returning a reference to the fixed policy |
| Core features `witness-abi` and `witness-runtime` | Guest dependency `cbcl-witness-wasm` and host feature `cbcl-witness/wasm` |

The earlier crate split rebuilt the example modules. Keep those original
artifacts for historical replay. The source syntax change described below
preserves the signed format and requires no new module pins.

## Reading a witness

Read `(witness target expression)` as “each occurrence of this target must satisfy this expression”. The target is `cast` for a sealed nomination or the declared verb for an act. Use `all` or `any` to combine checks in the same scope.

```lisp
(witness pay
  (authorised (context act signer) :recipient :amount))
```

Here `authorised` is a predicate declared in the same dialect. Its first argument comes from the authenticated envelope. The next two come from the signed act. The proof travels separately in the signer's `:authorised` witness field.

Start with the obligation. `(witness mint (mint-policy (may (mint ?sender))))` asks a named theory whether the signer may mint. Look up `mint-policy` in the **same signed dialect**. Its nested `lang` selects the interpreter. The question and the facts are local to this choice.

| Declaration | Call | Evidence |
|---|---|---|
| `(theory name (lang …))` | `(name proposition)` | The theory can answer from declarations and typed inputs alone. |
| `(predicate name (parameters…) (lang …))` | `(name arguments…)` | The current subject must supply a proof under `:name`. |

Both forms use the same module registry, pin check, fuel meter and three verdicts. The dialect defines a single namespace for verifiers. Duplicate names and unbound calls fail installation. `(lang treasury …)` around a message still selects its message dialect.

## Proof-carrying acts

A predicate may check a computation, an attestation or another form of evidence. The dialect selects its inputs. The host authenticates the complete message. The profile verifies the evidence against the selected values and the proposal challenge.

```lisp
(predicate computation (program input output)
  (lang route-certificate-v1
    :pin "f1220c90b483c74fc8b821276d787651dd2c04fbf1d6b8bbf091643423ac1fe2a7a67"
    :fuel 5000000))

(witness publish-result
  (computation :program :input :output))
```

The [routes dialect](../../crates/cbcl-parser/examples/proof_carrying_act/shortest-path.cbcl) asks whether a submitted cost is optimal for a directed graph. The act below has three vertices numbered from 0 to 2. Each edge records a source, destination and cost. The evidence includes the proposal challenge, an ordered list of edge indices and one lower bound per vertex. The challenge is abbreviated here.

```lisp
(signed @worker
  (lang routes
    (publish-result @dispatch
      :program shortest-path
      :input (3 (0 1 4) (1 2 5) (0 2 12))
      :output 9
      :thread "route-42" :caused-by begin
      :witness ((@worker :computation
        (inline (route "f1220…" (0 1) (0 4 9))))))))
```

Edges 0 and 1 exhibit a route costing 9. The [profile](../../crates/cbcl-parser/examples/proof_carrying_act/guest.rs) also checks every edge from `u` to `v` to establish that the difference `label[v] - label[u]` never exceeds the edge cost. Adding those inequalities along any route proves that its cost is at least 9. Changing the direct edge cost from 12 to 6 breaks that proof, even with a fresh signature.

Run the [example](../../crates/cbcl-parser/examples/proof_carrying_act/main.rs) with `cargo run -p cbcl-parser --example proof_carrying_act`. It signs the act with a deterministic test key and delivers the certificate separately. The receiver first reports `Pending` and then `Accepted`. The verifier runs the locally installed, pinned Wasm guest. Messages cannot supply executable code.

### Selecting act data

| Term | Source |
| --- | --- |
| `(context act content)` | The positional payload of the innermost simple act. As in the message parser, an omitted payload becomes `()`. |
| `:input` | The value of the top-level application parameter `:input` on that act. |
| `(field p :input)` | A scalar supplied by participant `p` in the witness, subject to verification. |
| `(context act signer)` | The authenticated signer key. |

Use `(= :kind (literal :draft))` to check for a keyword value. In a predicate argument or built-in test, `:kind` reads a field, while `(literal :draft)` supplies data. Set members, field names in `(field p :name)`, adapter declarations and theory propositions keep their own syntax. `(context act signer)` is also available on the signed nomination. The host must authenticate the signed envelope before relying on this identity.

**Sender and signer.** In `(tell :sender @alice)`, `:sender` records a routing claim. Reading it cannot establish who signed the act. In a witness, `(context act signer)`, its canonical spelling `sender`, and the theory slot `?sender` all refer to the authenticated signer. None reads the `:sender` parameter. CBCL rejects `:signer` as a top-level act parameter, a shape field on that act or a claim in a witness row. Use a descriptive name such as `:claimed-signer` for a separate application claim.

The [core keyword classifier](../../crates/cbcl-core/src/keyword.rs) determines which names a witness may select.

| Name | Meaning |
| --- | --- |
| `:sender`, `:from`, `:to`, `:thread`, `:caused-by` | Routing and causal metadata |
| `:signer` | Reserved for the envelope identity |
| `:witness` | Evidence attachment in a guarded dialect |
| `:replaces`, `:escrow-prev`, `:escrow-deps`, `:escrow-nonce` | Bookkeeping used by the state machine |

These names are unavailable to act field selectors, `(field p :name)`, application slots in theory questions and dynamic snapshot selectors such as `(at :cut)`. Installation checks every alternative, including the branches of `any`. Matching uses the entire key. For example, `:escrow-next` remains available. The options `:pin` and `:fuel` are local to the language header and remain ordinary act fields elsewhere. Keyword values such as `:label :signer` and opaque nested data keep their meaning.

Application fields and positional content are valid only in act obligations. Named lookups use the same unexpanded simple act that supplies the challenge. A nested field, a keyword in value position or a witness row cannot supply a missing act parameter. Missing or ambiguous fields make the individual test `Invalid`. The usual `any` rules still permit an explicitly declared alternative.

The adapter receives each typed argument under its formal name in `call.bindings`. Lists retain their order, nesting and atom types. For example, the integer `9` differs from the string `"9"`. Compare structured values with `=` or pass them to a profile. Set members remain scalar. Each selected value allows at most 256 nodes, 4 KiB of atoms and depth 32. Larger inputs can use signed content addresses with a profile that verifies the evidence against those addresses.

## In-band witness languages

The issuer can publish rules in the dialect and use them to decide who may perform an act. The `theory` declares the policy. Its `lang` selects Spindle. The `mint-policy` call asks a question about the signer. The dialect hash commits to both, including the priority of the rules.

```lisp
(set accredited @alice @bob)
(set frozen @bob)
(theory mint-policy
  (lang spindle
    :pin "f1220dea6a063d1863a337581a4c9e686c4ed85da37d4828810264d7aabe45797cf32"
    :fuel 20000000
    (from accredited eligible)
    (from frozen suspended)
    (normally permit (eligible ?h) (may (mint ?h)))
    (normally freeze (suspended ?h) (forbidden (mint ?h)))
    (prefer freeze permit)))

(witness mint
  (mint-policy (may (mint ?sender))))
```

Both signers are accredited. Alice can mint. Bob is suspended, and the dialect gives the prohibition priority. Run `cargo run --locked -p cbcl-spindle --example mint` to see both decisions. The [complete treasury dialect](../../crates/cbcl-spindle/examples/treasury.cbcl) derives accreditation from the issuer's explicit statements about a bank. These statements are assertions by the dialect issuer. To require a credential signed by the bank itself, add a credential predicate under `all` alongside the language goal.

### Scope

A dialect may declare several independent Spindle theories. Each has its own declarations, `from` bindings, priorities, semantics pin and allowance. They can reuse a local name such as `eligible`. Invoking one theory cannot add facts to another. Each call starts afresh, including a second call to the same theory.

| Name in the example | Where it is bound |
|---|---|
| `mint-policy` | The dialect declares this verifier. The operator at the head of the call selects it. |
| `spindle` | The interpreter selected inside this declaration. |
| `accredited` | A set in this dialect. |
| `eligible` | A local input to this one theory. |
| `?h` | A variable local to a Spindle rule. |
| `?sender` | A slot in the question. CBCL supplies the authenticated signer on each call. |

An `all` or `any` can combine several calls. For example, `(all (mint-policy (may (mint ?sender))) (permit :amount))` requires both permission under the theory and a separate permit for the proposal. The permit proof belongs in the signer's `:permit` field.

### Migrating draft dialects

The [source parser](../../crates/cbcl-parser/src/witness_syntax.rs) lowers the following spellings before computing the signed dialect bytes. Both parser builds use the same transformation. Rust hosts constructing `Dialect.witnesses` directly supply the signed forms.

| Source | Signed form |
|---|---|
| `(witness pay …)` | `(witness (act pay) …)` |
| `(permit (context act signer) :amount)` | `(verify permit sender (content :amount))` |
| `(mint-policy (may (mint ?sender)))` | `(verify mint-policy (may (mint ?sender)))` |
| `(context act content)` | `(content)` |
| `(literal :draft)` | `:draft` |
| `:pin "digest" :fuel 5000000` | `(semantics "digest" 5000000)` |
| `(at :cut)` in a thread read | `(at (content :cut))` |

Equivalent forms retain the same dialect hash and proposal challenge. For a flat act target, call the verifier directly. Inside an existing `(act verb)` obligation, bare keywords still denote literals. The parser resolves forward declarations before distinguishing evaluated predicate arguments from an opaque theory proposition. Built-in witness operators and `signer` are reserved as verifier names. Rename any existing `:signer` claim and re-sign the changed dialect.

Earlier drafts using unnamed language blocks, unpinned interpreters or symbolic thread types require migration. Choose a local name, pin the execution profile, name each proof field after the local predicate and use an explicit historical cut. If these changes alter the signed bytes, reissue the dialect and presentations together. Keep the original verifier revision and artifacts for prior transcripts. See [typed thread bindings](#typed-thread-bindings).

### Pinning execution

After the adapter name, write `:pin "digest" :fuel units` exactly once, in that order. In the example above, `spindle` names the language, the digest selects the executable and its execution rules, and `20000000` sets the fuel allowance. All three are part of the signed dialect. The call refers to the local verifier by name.

#### Wasm versioning

Two participants can both support Wasm binary format 1 and still run different versions of Spindle. CBCL checks the **semantics pin** before either validation or verification.

| Layer | How the version is identified |
|---|---|
| Wasm binary format | All bundled modules start with `00 61 73 6d 01 00 00 00`. The last four bytes encode version 1. The [WebAssembly specification](https://webassembly.github.io/spec/core/binary/modules.html#binary-module) permits new features without changing that field. |
| CBCL execution profile | `cbcl-witness-wasm-v1` and `cbcl-witness-wasm-v2` identify the request format and runner. Both use the same resource limits, allowed instructions and fuel accounting. This implementation uses Wasmi `0.46.0` and Postcard `1.1.3`. |
| Language adapter | The pin covers the exact compiled `.wasm` file, including the solver linked into it. Different bytes produce a different pin even if the package version stays the same. |

The [runtime](../../crates/cbcl-witness-wasm/src/runtime.rs) selects v1 for `cbcl_run` or v2 for `cbcl_run_v2`. A module exporting both runners is ambiguous and fails registration. The runner and its execution profile are committed in the pin. Each `\0` represents one zero byte. The prefix is ASCII and the digest is lowercase hexadecimal.

```text
prefix = "cbcl-witness-wasm-v<N>\0wasmi-0.46.0\0postcard-1.1.3\0"
pin    = "f1220" + hex(SHA256(prefix || wasm_bytes))
```

Replace `<N>` with `1` or `2`. Use `cbcl_spindle::module().semantics()` to obtain the pin for the bundled [Spindle module](../../crates/cbcl-spindle/src/spindle.wasm). A plain file checksum omits the profile prefix. The pin alone cannot tell a reader which executable to download. CBCL performs no version negotiation or automatic upgrades.

#### Upgrades and historical replay

| Change | Effect on a signed policy |
|---|---|
| Rebuild with identical bytes under the same profile | The pin stays the same. |
| Change the adapter bytes | Compute a new pin and reissue the dialect to use it. |
| Change the interpreter, codec, guest interface, fuel schedule or resource rules | Define a new execution profile and recompute the pin, even for unchanged module bytes. |
| Change only the fuel allowance or a policy rule | The semantics pin stays the same. The signed dialect hash changes. |

For example, a treasury thread started under module A still requires A after the issuer publishes module B. A host with only B returns `Unknown` for A. It cannot substitute B under the name `spindle`. If both use the same profile, a registry can retain both modules and select by pin. Replaying a different profile also requires a runtime that implements that profile.

Archive the exact module, its execution profile, the signed dialect and the authenticated evidence. Check the [rebuild procedure](../../crates/cbcl-spindle/README.md#rebuilding-the-guest) before relying on a source build. If the bytes differ, use the archived module for historical replay. New roots can select a reissued dialect. Unpinned declarations fail installation and require reissue.

#### Execution limits

CBCL accepts only locally registered modules and checks the pin computed from their bytes. Each invocation gets fresh memory, globals and fuel. The only host input is the encoded request. The guest has no imports, clock, random source or network. The profile excludes start functions, memory64, multiple memories, SIMD and floating-point operations with platform-dependent NaN results.

| Resource | v1 and v2 limit |
|---|---|
| Module and encoded request | 2 MiB each |
| Linear memory | One memory with declared maximum of at most 256 pages (16 MiB) |
| Table | One table of up to 4,096 elements |
| Interpreter | Wasmi 0.46.0 default costs and stack limits with eight-byte registers |
| Signed fuel | 1 through 20,000,000 per call, covering guest allocation and execution together |
| Total reserved fuel | 100,000,000 for validation, then 100,000,000 per evaluated scope |

Structural installation checks the header and binding syntax. Profile-aware validation checks every referenced goal, including alternatives under `any`. A missing or mismatched module leaves validation pending. A known invalid declaration rejects the dialect. This prevents an unsupported alternative from concealing a declaration that another participant rejects.

Every expanded goal reserves its entire allowance before resolving inputs. An `every` over six occupants at 20 million each exceeds the scope cap, even when some inputs are missing. Exceeding the work or fuel cap for a scope invalidates that scope, even if another branch of `any` succeeds. Within a valid pass, guest traps, fuel exhaustion and invalid return codes fail that invocation. After successful validation, a goal returning `Unknown` participates in the usual three-valued logic. Each replayed source root has its own passes.

A host that cannot run the profile leaves it unavailable. Local timeouts or interruptions supply no evidence of invalidity. Hosts remain responsible for their registry, physical resources and scheduling. Both kinds of verifier run inside the same Wasm boundary.

#### What does fuel guarantee?

A call with allowance `F` consumes at most `F` units of metered guest work. If the guest needs more, the invocation returns `Invalid`. A solver that explores every subset of `n` facts can still need exponential work to reach an answer. Fuel stops that search even if the solver would eventually find a proof.

To guarantee an answer for every permitted input, an adapter needs a separate worst-case cost bound in terms of input size and a proof that the allowed inputs fit its budget. The [Lean fuel model](#checking-execution-against-lean) proves the cutoff. It gives no wall-clock deadline or single limit for an entire thread. Host work such as resolving evidence and encoding the request falls outside guest fuel.

The [Spindle guest](../../crates/cbcl-spindle/guest/src/policy.rs) also checks the size of the grounded theory before enumerating substitutions. Three independent variables with 7 choices each produce 343 instances. That rule alone exceeds the 256-entry limit. The verifier rejects it before expanding the rule. Priority pairs have a separate 2,048-entry limit.

[WitnessScope](../../lean-cbcl/LeanCbcl/WitnessScope.lean) proves the exact sum-of-products bound for this planning algorithm and the condition under which an adapter-specific cost bound implies a completed run. The [Rust comparison](../../crates/cbcl-spindle/guest/src/policy.rs) exercises 5,000 plans against the [Lean oracle](../../lean-cbcl/WitnessScopeOracle.lean). This establishes a limit on expansion. The solver's subsequent runtime and the cost of credential verification still depend on their implementations.

### Binding language inputs

Use `(from <source> <local-name>)` in any language block. CBCL reads the source and supplies the resulting typed set under the chosen name. In the example above, `eligible` sees the members of `accredited`. The adapter decides what those members mean in its language.

| Binding | Value under the local name |
| --- | --- |
| `(from frozen suspended)` | The declared set `frozen`, literal or pinned, becomes `suspended`. |
| `(from (thread registry issuers (at "f1220…")) accredited)` | The `issuers` set at a fixed cut of the bound registry becomes `accredited`. |
| `(from (thread registry issuers (at :cut)) accredited)` | The act supplies the cut digest in its signed `:cut` field. |

The signed block includes the sources and local names. The local names must be unique within that block. Several names may refer to the same source. A named set may be declared later in the dialect. A dynamic cut requires an [application field](#selecting-act-data) in act scope. CBCL validates these constraints before dispatch, including branches of `any` and blocks in unsupported languages.

CBCL resolves the whole block before calling the language. A bad pin or mismatched provenance makes this leaf `Invalid`, including when another source is missing. Otherwise any missing source yields `Unknown`. Only complete inputs reach the adapter. An empty set is complete and retains its declared element type when it comes from state. Other leaves continue to combine through `all` and `any`.

### What context can a witness use?

| Source | Predicate argument | Slot in a theory query |
| --- | --- | --- |
| Authenticated signer | `(context act signer)` | `?sender` |
| Participant bound by `every p …` | `(key p)` | `?subject` for the innermost participant, otherwise the signer |
| Signed application field on an act | `:amount` | `?amount` |
| Signed positional payload | `(context act content)` | No slot |
| Scalar claimed in a participant's attachment | `(field p :organisation)` | No slot |
| Number of role occupancies | `(count cast)` or `(count (role reviewer))` | No slot |
| Constants in the dialect | Scalar literals | Constants supported by the language |

For example, a predicate can receive the signer, reviewer key, claimed organisation and paper identifier together. The profile must authenticate the claim using that reviewer's evidence.

```lisp
(witness submit
  (every p (role reviewer)
    (clearance (context act signer) (key p)
      (field p :organisation) :paper)))
```

The adapter also receives its name, signed declarations, subject, resolved evidence and the [proposal challenge](#construct-and-replay). Supply typed sets explicitly with `from`. A guest cannot inspect the host's complete store or ask for an undeclared thread.

In a language goal, CBCL reserves `?sender` and `?subject`. Every other slot selects one unambiguous, top-level application parameter in act scope. Routing keys and `:witness` are excluded. Bindings preserve CBCL types. The adapter receives data without textual substitution. Variables in the declaration block belong to its language and never capture these slots. A goal may reference at most 32 distinct slots and costs 256 additional work units plus one per slot and one per `from` binding.

### Spindle semantics

Use `cbcl_spindle::Spindle::new()` with `AdmissionMonitor::with_profiles` or `Spindle(existing_provider)` to register additional adapters. The [adapter](../../crates/cbcl-spindle/guest/src/policy.rs) implements a bounded, single-head fragment of SPL. The [manifest](../../crates/cbcl-spindle/guest/Cargo.toml) pins the upstream reasoner. A changed executable needs a new semantics pin.

* Use `(given fact)` for a ground fact. Use `(always label body head)` for a strict rule, `normally` for a default and `except` for a defeater. A body can be a literal, `(and ...)` or `()`. Every head variable must occur in the body. `(prefer stronger weaker)` refers to named rules. Priorities must be acyclic.
* Literals support `not`, `may`, `must` and `forbidden`. Use `(predicate pay ((from symbol) (to symbol) (amount integer)))` to constrain arguments. The inferred sort `any` permits symbols and integers. Arity must agree across uses. The adapter excludes arithmetic, nested terms, live time and external calls.
* `(from accredited eligible)` creates a unary fact per member of a declared set. The Spindle adapter maps state `agent-key` values to symbols and `integer` values to integers. It rejects unsupported element types and incompatible predicate sorts, even for an empty set. A set may pin a [state snapshot](#sets-from-another-thread). A missing snapshot leaves the query undecided, even when it only supplies exceptions. Later source changes cannot alter an earlier pinned snapshot.
* Variables range over the matching values in rule constants, goal bindings and bound sets. Limits are eight arguments per literal, 16 premises per rule, 256 ground facts and rules combined, and 2,048 ground priority edges. Exceeding a limit fails the check. Use `:witness ()` when no other evidence is needed. The adapter rejects a presenter-supplied attachment under the theory name (here `:mint-policy`).
* After normalization the goal is `Invalid` if Spindle derives a defeasible refutation (`-d`) or proves an opposing literal. Otherwise a strict or defeasible proof (`+D` or `+d`) gives `Valid`. The remaining cases are `Unknown`. Absence of strict proof (`-D`) alone leaves room for a default.

### Implementing a language adapter

Depend on `cbcl-witness-wasm` with its default features in a Rust guest. Implement `fn run(request: Request) -> Verdict` and use `cbcl_witness_wasm::witness_adapter!(run)` in a wasm32 library. The [Spindle guest](../../crates/cbcl-spindle/guest/src/lib.rs) and [test adapters](../../crates/cbcl-spindle/guest/examples/witness_fixture.rs) show both paths.

The [ABI](../../crates/cbcl-witness-wasm/src/abi.rs) encodes a Postcard request in field order. CBCL supplies the language name, parsed declarations, goal, scope and ordered local names. It removes the shared `semantics` and `from` forms first.

For a theory the ABI `goal` is the proposition and binding keys are slots such as `?sender`. For a predicate the ABI `goal` is the formal parameter list and binding keys are those names, such as `key` and `organisation`. The [researcher guest](../../crates/cbcl-vc/guest/src/lib.rs) checks this schema, the issuer set and the supplied presentation. The registry receives the interpreter name. Only the local declaration name selects evidence.

* During validation, `call` is absent. Check the private declarations and goal. Only `Valid` succeeds.
* During evaluation, `call` supplies slot bindings, typed inputs, statement, subject and optional resolved evidence. Literal sets contain atoms. Snapshots retain their declared scalar type even when empty. The guest decides how to convert them.
* V2 appends a Postcard `Option<String>` to the v1 request. It must be absent during validation and present during evaluation. The signer comes from the authenticated envelope. The subject comes from the innermost participant binding and can differ inside `every`. Use `abi::SignedRequest` and `witness_adapter!(v2, run)` when the verifier needs the signer independently of its arguments.
* Other guest toolchains can export `memory`, `cbcl_buffer(i32) -> i32` and one runner, either `cbcl_run() -> i32` or `cbcl_run_v2() -> i32`. CBCL passes the request size, copies the request to the returned byte offset, then calls the runner. Return 0 for `Invalid`, 1 for `Unknown` or 2 for `Valid`.

On the host, enable `cbcl-witness/wasm` (Rust 1.83 or newer). Register a `LanguageModule::new(bytes)` through `Profiles::language`. Registry lookup is trusted host code. It supplies a module for the requested name, pin and phase. The host validates the digest independently. Keep the registry stable throughout replay.

### Checking execution against Lean

[WitnessBudget](../../lean-cbcl/LeanCbcl/WitnessBudget.lean) proves that a charged machine finishes successfully exactly when a finite derivation fits its fuel. Exhaustion includes machines that loop forever. The model also covers exact reservation, pin selection, validation, typed input resolution, replay and agreement under a simulation of charged transitions.

The [Rust probes](../../crates/cbcl-spindle/tests/metered.rs) compare actual Wasm execution with the [Lean oracle](../../lean-cbcl/WitnessBudgetOracle.lean). The 1,728 cases vary the declaration kind, presence of local evidence, module selection and fuel allowance. The oracle fixes the charges for these small test programs. The proof assumes correct VM instrumentation, deterministic transitions, faithful encoding and digest binding. It does not verify Wasmi or the Rust compiler.

```sh
scripts/build-witness-modules.sh --check
cargo test --locked -p cbcl-spindle --test metered -- --include-ignored
cargo test --locked -p cbcl-spindle-guest --lib expansion_plan_matches_lean -- --ignored
```

### Checking shared bindings against Lean

[WitnessFrom](../../lean-cbcl/LeanCbcl/WitnessFrom.lean) models source resolution and dispatch for arbitrary typed values. It proves exact local lookup, order independence, missing and invalid outcomes, and stability when immutable evidence arrives. It assumes the installed names are unique, the source identity and digest checks are faithful, and the language has fixed semantics. [WitnessState](../../lean-cbcl/LeanCbcl/WitnessState.lean) proves that a single typed thread read through this binding preserves all three verdicts.

The [Rust admission test](../../crates/cbcl-spindle/tests/threads.rs) compares both the verdict and adapter invocation count against [the live Lean oracle](../../lean-cbcl/WitnessFromOracle.lean). Its 768 cases cover two independent choices of eight sources, both declaration orders, available and missing cuts, and three witness contexts. The test uses a second language that checks set difference. Run it after `make proof`.

```sh
cargo test --locked -p cbcl-spindle --test threads shared_from -- --include-ignored
```

### Checking Spindle against Lean

[WitnessLanguage](../../lean-cbcl/LeanCbcl/WitnessLanguage.lean) checks the [Rust decision table](../../crates/cbcl-spindle/src/decision.table) and proves its modeled fold agrees with the declarative verdict for every finite stream of classified conclusions. It also covers input binding, missing inputs, replay under immutable evidence growth and the obligation required for quorum finality. [SpindleBridge](../../lean-cbcl/SpindleBridge.lean) imports the upstream Lean modal reasoner and proves that on its completed ground closure, acceptance is equivalent to positive support with no refutation or proved opponent.

```sh
scripts/check-spindle-bridge.sh
cargo test --locked -p cbcl-spindle
```

The script uses the Cargo checkout by default. Set `SPINDLE_ROOT` to reuse a local build whose Lean sources match the pinned revision. The script compares the Lean output with 108 checked-in cases varying the grant and prohibition rule kinds, priority, accreditation and suspension. The [Rust tests](../../crates/cbcl-spindle/tests/language.rs) run those same cases through parsing, grounding, the upstream Rust solver and admission. A [payment test](../../crates/cbcl-spindle/tests/quorum.rs) checks the exact amount and durable restart. These comparisons exercise the compiler and solver on concrete inputs. Universal equivalence of those executables remains outside the proof.

## Peer review

The [complete dialect](../../crates/cbcl-vc/examples/peer-review.cbcl) separates **which institutions qualify** from **who may attest to an affiliation**. This excerpt abbreviates the issuer identifier.

```lisp
(roles (author (* reviewer)))
(set universities "Sydney" "Melbourne" "ANU")
(set accreditation-authorities "did:key:z6Mk…")
(predicate researcher (key organisation)
  (lang w3c-researcher-jwt-v1
    :pin "f122008a79971daef4d89739cda1511fbb5cdc64f46577af3db75ff1a0662c7c9ff42"
    :fuel 20000000
    (from accreditation-authorities issuers)
    (at "2026-07-01T00:00:00Z")))
(witness cast
  (all (= (count (role reviewer)) 2)
       (distinct p cast (key p))
       (every p cast
         (all (member (field p :organisation) universities)
              (researcher (key p) (field p :organisation))))
       (distinct p cast (field p :organisation))))
```

A reviewer cannot establish accreditation by filling in an approved name. The predicate checks the exact organisation and CBCL key against a signed credential. The conclusion concerns the three represented affiliations. It cannot exclude other undisclosed affiliations.

Both `roles` and the legacy `:roles` are accepted. A dialect may declare roles only once. There is at most one witness rule for the cast and one per named act. All applicable rules must pass. The R6 cast root and the first protocol act are separate messages. In this example the root nominates the cast and the subsequent `submit` cites that root.

```lisp
(with-roles ((author @alice) (reviewer @bob @carol))
  :dialect "f1220…"
  :witness ((@alice :organisation "Sydney" :researcher (inline "…"))
            (@bob :organisation "Melbourne" :researcher (ref "f1220…"))
            (@carol :organisation "ANU" :researcher (inline "…")))
  (signed @alice (hello :thread "review-42" :caused-by begin)))
```

The addresses and proofs above are abbreviated. Authenticate the whole message, including the role bindings and the attachment, before relying on a witness.

### Require a credential for each review

In the [journal dialect](../../crates/cbcl-vc/examples/credentialed-review.cbcl) the editor nominates the reviewer. Each review requires an issuer-signed credential for the key that signed the act. **The act signature is the proof of possession.**

```lisp
(define journal (cbcl) @publisher
  (roles (editor reviewer))
  (extend review (decision) :from reviewer :to editor
    (tell @editor decision))
  (shape review (require :organisation string))
  (protocol (then begin review))

  (set accreditation-authorities
    "did:key:z6MkmNL6xksdEJENGk9Z1qqGsY5njKQdjU1UhnUEUvWyQUVX")
  (predicate researcher (key organisation)
    (lang w3c-researcher-same-key-v1
      :pin "f12208e0a14ba1efb43e81cb4c8d9fdf1fc9717b4217f4786cbae596a0dd3c2749906"
      :fuel 20000000
      (from accreditation-authorities issuers)
      (at "2026-07-01T00:00:00Z")))

  (witness review
    (researcher (context act signer) :organisation)))
```

[The example](../../crates/cbcl-vc/examples/credentialed_review/main.rs) uses one Ed25519 key for the actor and the credential subject. The issuer signs a compact `vc+jwt` with this subject. The key below is abbreviated.

```json
{
  "credentialSubject": {
    "id": "did:key:z6Mko9hT…",
    "organisation": "Sydney",
    "accredited": true
  }
}
```

The CBCL actor name is `@z6Mko9hT…`. Both spellings must contain the same complete canonical Ed25519 Multikey. The profile accepts a single raw credential and rejects `cbclKey` claims and `vp+jwt` presentations.

1. The host verifies the trusted editor's signature on the nomination. This pins the dialect and binds the reviewer role to a key.
2. The reviewer attaches the credential to the review, either inline or by reference. For example, `:witness ((@z6Mko9hT… :researcher (ref "f1220…")))` commits to the credential by address. The reviewer signs the entire act including that commitment, the decision, the thread and the causal references.
3. The host verifies the **complete signed envelope** using the key in the actor name before witness evaluation. CBCL checks the signer against the reviewer role. A host that supplies an unchecked actor name has not established possession.
4. The [same-key guest](../../crates/cbcl-vc/guest/examples/same_key.rs) verifies the issuer signature, accepted issuer set, accreditation, organisation and validity interval at the dialect's fixed instant. It checks that the credential subject, the supplied key argument and the evidence row all identify the authenticated signer. Even inside `every`, the participant cannot substitute for that signer.

Only an act can use this profile. A nomination signed by the editor cannot establish possession of each participant's key. For a cast or a separate wallet key, use the [presentation profile](#w3c-researcher-profile).

### Golden vectors for act admission

Replay the [fixed vectors](../../crates/cbcl-vc/vectors/credentialed-review.json) offline from the repository root.

```sh
cargo run --locked -p cbcl-vc --example credentialed_review
cargo test --locked -p cbcl-vc
```

Each row starts from the same nomination in a fresh monitor. A valid act signature permits the monitor to wait for the referenced credential. An invalid signature fails before the evidence is consulted.

| Decision | Evidence | Act signature | Result |
| --- | --- | --- | --- |
| Accept | Reviewer's VC | Original | Pending → Accepted |
| Reject | Same VC | Fresh signature on the new decision | Pending → Accepted |
| Reject | Same VC | Copied from the original decision | Authentication failed |
| Accept | Editor's VC | Fresh reviewer signature | Pending → Rejected |

The credential can be reused across acts. Each changed message requires a fresh signature. The vectors model independent admission attempts. The protocol determines whether multiple reviews can coexist.

The JSON contains a root, four review attempts and two compact credentials indexed by evidence address. Decode `signingInput` and `signature` as unpadded base64url. The signing input is the canonical encoding of the parsed CBCL message converted to an S-expression. The evidence address commits to the exact `vc+jwt` as a CBCL string atom. The standard witness `challenge` is included for comparison. This profile requires no wallet signature over it.

The [test generator](../../crates/cbcl-vc/examples/credentialed_review/vectors.rs) compares generated data against the committed vectors. Its signing keys are public test material. This profile checks historical eligibility and does not check live revocation.

## Running the peer review example

Run these commands in the workspace root. The first checks the dialect. The second exercises admission, state snapshots and the three-valued evaluator. The third checks the signed accreditation and presentation fixtures.

```sh
cargo run -p cbcl-cli -- verify < crates/cbcl-vc/examples/peer-review.cbcl
cargo test -p cbcl-parser --test witness
cargo test -p cbcl-vc --test peer_review
```

Rust callers constructing a `Dialect` struct literal must add `threads: Vec::new()` and `witnesses: Vec::new()` for existing dialects. Serde defaults both fields for old records. Exhaustive matches on `CausalViolation` must cover the new `Witness` variant.

## Evaluation

* `cast` enumerates every role occupancy in the sealed root. `(role name)` restricts it to a declared role. `(context act signer)` is the authenticated signer. `every` evaluates its body once per occupancy. `distinct` requires pairwise unequal projected values. `count` counts occupancies, including the same key in different roles.
* `(key p)` produces a key symbol. `(field p :name)` reads a scalar supplied by the corresponding witness row. Values are typed. A symbol and a string of the same spelling differ. `=` compares values and `member` tests membership in a named set. Authenticate every material claim with a predicate.
* A direct call resolves one named declaration. The innermost bound occupant is the subject, defaulting to the signer. The field named after the local verifier supplies the evidence. Each predicate requires its own field. A theory can omit it.
* A rule requires an attachment even when it uses only facts already in the message. Use `:witness ()` in that case. A whole row list or a proof can be carried as `(inline value)` or `(ref "address")`. The address is a native SHA2-256 multihash of canonical typed bytes. Objects supplied to `Evidence::insert` are checked against the requested address. The store never replaces matching objects.
* `Invalid < Unknown < Valid`. Conjunction and `every` take the minimum. Disjunction takes the maximum. Missing referenced objects and unavailable profiles yield `Unknown`. An authenticated omission, malformed row or failed proof yields `Invalid`. A local timeout cannot establish invalidity. Only `Valid` admits. No evidence link is a causal predecessor or a vote.
* The implementation limits the program to 2,048 nodes and 128 KiB of atoms. Each attachment or referenced object allows 16,384 nodes and 1 MiB of atoms. The depth limit is 32. Predicate arity is limited to 32 and scalar terms to 4 KiB. Each scope allows 256 occupancies and 65,536 work units. Each rule costs one unit, a collection loop additionally costs the cast size, and each verifier call additionally costs 256 plus its slots and input names. Both predicate and theory calls also reserve signed fuel. No code is loaded from messages.

## Construct and replay

1. Install the agreed dialect. Sign and pin its canonical hash. Trust in the dialect, its issuer policy and the agreed profile implementations is a prerequisite.
2. Build the proposed message including its signer identity, recipients, thread, content, causal references and any application nonce. Compute `witness::statement` for each scope before attaching evidence. The challenge is the native address of `(cbcl-witness-v1 "dialect-hash" scope signer anchor simple)`. The cast root uses `(cast bindings)` as its anchor. A thread-bound cast uses `(cast bindings (threads thread-bindings))`. Later acts use `(root "completed-root-address")`. A role-free opener uses `begin`. The simple message omits the witness pair. The scope symbol is `cast` or `act`.
3. Collect evidence bound to that proposal. Attach it and authenticate the completed representation. Only the completed message address can be cited by a successor.
4. Use `cbcl_witness::AdmissionMonitor::with_profiles` with an authenticated transport gate and a fixed implementation of `Profiles`. Call `provide_evidence` or `provide_snapshot` as dependencies arrive and run `drain_ready`. Pending roots block descendants. `AdmissionMonitor::new` uses `NoProfiles`, which can check built-in rules and leaves external checks undecided. The parser's `state_exports::admit_with_evidence` supports authenticated acts and accepted histories, including role-free threads. Context-free execution cannot supply this authentication.
5. Archive dependencies with the transcript, including the [pinned adapter and execution profile](#upgrades-and-historical-replay) for each witness language. Historical verification uses signed inputs. A requirement about the receipt of a completed signed act needs a later confirmation citing it. A check of eligibility at a fixed date cannot date the act itself.

## Explaining a witness

Any participant with the authenticated messages, agreed dialects, pinned modules and supporting evidence can compute the witness verdict locally. A participant can check another holder's presentation without possessing the holder's signing key. A transcript containing references alone can leave verification pending.

Use `cbcl_witness::explain` in place of `cbcl_witness::verify` when the caller needs diagnostics. Both use the same evaluator. The report observes a single pass with the same validation, metering and source checks. It has no authority to admit an act.

```rust
let report = cbcl_witness::explain(dialect, message, cast, root, evidence, profiles);
println!("{report}");
for dependency in report.missing() {
    println!("{dependency:?}");
}
```

For a message already authenticated by an admission monitor, use `monitor.explain_witness(&hash)`. This returns `None` for an unknown message. It reads the monitor's current evidence without changing its queue or admission state. The monitor still checks structure, roles, causality and root admission separately. A valid witness alone cannot admit a message.

Run `cargo run --locked -p cbcl-spindle --example mint` to see Bob's blocked mint.

```text
Invalid
  act mint → signer @bob → verify mint-policy (spindle) → the theory proves an opposing conclusion
```

Each diagnostic has a structured path and reason. A path can identify a source root, cast or act, signer, participant, zero-based `all` or `any` branch, named verifier, adapter, input and projected field. The report retains the blockers for the final verdict. A successful alternative suppresses failed branches. Validation of every referenced verifier still applies before evaluating alternatives.

### Resolving missing inputs

`report.missing()` yields unique, currently visible dependencies in a stable order for a pending witness. Recheck after supplying them. A referenced object can itself contain references.

| Dependency | What the participant needs |
|---|---|
| `Evidence(pin)` | The typed object matching the signed reference. Use `provide_evidence`. |
| `Snapshot(pin)` | The matching state projection. Thread reads require provenance from replaying admitted source messages. Use `provide_snapshot`. |
| `Thread(pin)` | An authenticated source nomination. Use `provide_thread`. |
| `Module(pin)` | An approved local module with the exact execution profile and pin. Replay with a registry that supplies it. |

A thread read can report a missing root and a missing snapshot together. Supply them in either order. A snapshot folded outside the admission monitor can satisfy a pinned set lookup. A thread read also needs the monitor’s record of the source root, dialect and field.

The report performs no network I/O. Never install code or trust a dialect just because a peer supplies it. Use `drain_ready` after delivering evidence to a monitor. The [route example](../../crates/cbcl-parser/examples/proof_carrying_act/main.rs) demonstrates delivery and replay.

A missing signed proof field makes an obligation invalid. An unresolved reference can be supplied later. An adapter may return `Unknown` with no missing object, for example when a theory cannot settle a question. A terminal report requests no dependencies. The report retains at most 128 diagnostics. If `truncated` is true, some details may be absent. The verdict still covers the full verification pass.

### Adapter diagnostics

The guest may optionally export an i32 global named `cbcl_reason` containing the memory address of a little-endian u32 reason code. The Rust guest macro `witness_adapter!(run, report)` provides a function `report(code)` for this purpose. The guest executes that write under ordinary fuel. The host reads the word after the normal metered return. No extra guest function runs. Only the original return value determines the verdict.

The local registry can supply fixed, one-based labels with `LanguageModule::with_reasons`. Missing, out-of-range or malformed codes fall back to a generic reason. The host never renders guest-provided free text. Paths can still identify participants, so keep reports local unless disclosure is intended. The Spindle label records the solver's outcome. It does not reconstruct a rule-by-rule proof.

Existing modules work without the optional export. Adding the export to a guest changes its executable pin. Changing a host label alone preserves the pin. Use the updated pins for new dialects and retain previous modules for historical replay. Diagnostic data stays outside signed message and dialect encodings.

[WitnessReport.lean](../../lean-cbcl/LeanCbcl/WitnessReport.lean) proves that discarding the report preserves the grounded verdict, that a reported proof reference is unresolved and occurs in a pending rule, and that observing a final code preserves the charged execution boundary. The [live Rust comparison](../../crates/cbcl-parser/examples/proof_carrying_act/oracle.rs) checks verdicts and missing counts across 540 proof deliveries. The [metered tests](../../crates/cbcl-spindle/tests/metered.rs) compare ordinary admission and reporting against the same Lean budget oracle.

## Static coordination analysis

Run the analyser before creating a thread. The input is a definition or a
source-first bundle. The report covers the final installed dialect. Installation
checks all definitions and resolves thread pins. Analysis performs no network
requests, executes no guest code and has no effect on admission or signing.

```sh
cargo run --locked -q -p cbcl-cli -- analyse coordination < dialects/example-collective-tickets.cbcl
cargo run --locked -q -p cbcl-cli -- analyse coordination --json \
  --validators @v0,@v1,@v2,@v3 < dialects/example-quorum-coin.cbcl
(
  printf '(dialects\n'
  cat crates/cbcl-spindle/examples/accreditation.cbcl
  cat crates/cbcl-spindle/examples/thread-treasury.cbcl
  printf ')\n'
) | cargo run --locked -q -p cbcl-cli -- analyse coordination
```

The treasury needs the registry root once at cast formation. Each mint reads
the historical projection of `registry.issuers` selected by `:cut`. A recipient
who already has that projection may replay the check locally. The report
identifies the pinned Spindle module and marks its internal semantics unknown.
The dialect makes no claim about the latest suspension status.

### Reading the minima

The report gives two answers per witness scope. The **minimum for success**
is the cheapest alternative assuming its checks succeed. The **complete
decision** identifies the least fixed set of observations sufficient to
distinguish all three verdicts in the independent-input model.

| Obligation on independent inputs | Minimum inputs for success | Inputs for a complete decision |
|---|---:|---|
| `(all A B)` | 2 | A and B |
| `(any A B)` | 1 | A and B |
| `(any A (all A B))` | 1 | A |
| `(any local-test A)` | 0 | A |
| Always false | Impossible | None |

A slot is a distinct root, snapshot pin, typed historical selector or
presentation under a subject and verifier. A local guard is a free slot.
Identical checks under the same bindings share a slot. The compiler folds
constant comparisons and literal membership, forms products for `all`, joins
alternatives for `any` and removes supersets. Multiple uses of one selector
cost one input. Different selectors can resolve to the same object at runtime.

In JSON, each `alternatives` row contains indices into `atoms`. Every atom
in a row is required for that route. `decision` lists the non-local indices
remaining across all rows. An empty row admits a local success. An empty
family has no successful world. The four `requirement` values are `local`,
`evidence`, `impossible` and `unknown`. Unknown can still carry structural
minima and an explanation. If expanding an expression exceeds the per-scope
work allowance, the whole plan is absent. A partial search never certifies
a minimum.

Rust callers can use `cbcl_parser::analyse_coordination(text, validators)`
or `cbcl_witness::coordination::analyse(dialect, validators)` with a verified
installation. `EvidencePlan::minimum_with` discounts slots already supplied.
For any decision index, `counterexample` returns a successful row and that
same row missing one atom. Treat every unlisted atom as false. No other row
can succeed in the second world, so a uniform observer ignoring the removed
atom would give the wrong answer in one of them.

### What requires agreement

* Each expanded protocol step reports its alternatives and `minimum_types`.
  A root or `begin` needs zero prior act types. A single citation can use
  any pooled single or `any` name. A multiple citation must cover the first
  `all` declaration, following the runtime. For a multiple citation,
  `indexed_senders` also lists the types required from every occupant of a
  sealed role across all fan-in declarations. For example, two types
  `ballot` and `receipt` can require three voters' ballots plus a receipt.
  The type minimum assumes the named predecessors are attainable. It does
  not count messages, prove enactability or imply a network request.
* A threshold is a read over admitted state. Its count can denote distinct
  acts, which need not have distinct authors. A freeze selects a causal cut.
  Concurrent earliest closes can fault. Neither form certifies global freshness.
* A host gate must prevent issuance forks per account. For two independent
  writers with durable caps and no intervening credits or transfers,
  `safe_split(rights, left, right)` checks the exact condition
  `left + right ≤ rights`. If it fails, both writers consuming their full caps
  is a counterexample. Opening allocations are instance data.
* Quorum-budget operations require `2f+1` signatures per certificate for a
  `3f+1` committee. A smaller uniform quorum permits two certificates whose
  only common signers are faulty. A larger one cannot be reached if all
  `f` faulty members abstain. This assumes honest signers refuse conflicting
  decisions. The runtime validates the supplied roster against the dialect.
  Without a bound roster or explicit fault count the threshold stays symbolic.

The report keeps these units separate. Its evidence model assumes independent
slot outcomes, authenticated and consistent inputs, an installed verifier
profile and successful validation and resource checks. It counts named
requirements per subject for `every`. Actual presentation counts depend on
the cast. Arbitrary language semantics, correlated guards, transitive source
production, message delivery and freshness can change the deployment cost.
No total number of network rounds, globally optimal allocation or global
consensus requirement follows from these counts.

### Checking coordination against Lean

[Coordination.lean](../../lean-cbcl/LeanCbcl/Coordination.lean) proves expansion
and absorption preserve the gate, each retained row is minimal, and
`cheapest_iff` establishes attainment and the lower bound over all successful
worlds. `verdict_iff` proves necessity and sufficiency for the three-valued
witness evaluator. `directRows_iff` and `minimumTypes_iff` prove the direct
type minimum against the existing Lean protocol justification rule.
Separate theorems cover quorum intersection, availability under abstention
and independent spending limits.

The [Rust integration test](../../crates/cbcl-parser/tests/coordination.rs)
compares installed dialects to the [live Lean model](../../lean-cbcl/CoordinationOracle.lean).
It checks 1,729 formulas with eight cache configurations each, 216
three-valued evaluations, 1,600 causal cases, 17 committee sizes and 900
allocation splits.
The comparison exercises the Rust implementation on those inputs. The
universal proofs concern the Lean model, with faithful lowering assumed.

```sh
make proof
cargo test --locked -p cbcl-parser --test coordination -- --include-ignored
cargo test --locked -p cbcl-cli --test coordination_cli
```

## Witnesses on quorum-certified bounded counters

A payment needs both evidence and spending capacity. For example, add these
declarations to a quorum-budget coin dialect whose `pay` operation takes an
integer amount. The host supplies the agreed permit module. The illustrative pin below is abbreviated.

```lisp
(predicate permit (amount)
  (lang permit-v1 :pin "f1220…" :fuel 5000000))
(witness cast (= (count (role holder)) 3))
(witness open (= :name "Example Coin"))
(witness pay (permit :amount))
```

Attach `:witness ()` to the outer nomination and the opening act. The
payment carries its permit inline or by reference. The challenge commits to
the witness-free payment, including the recipient, epoch, dependencies and
nonce. Copying the permit onto a second payment with a new nonce must fail
the profile check. A separately authorized payment can still exceed the
validator's remaining budget.

The [quorum API](quorum-runtime.md#witness-admission) checks the nomination
and opener when constructing a context. Each validator checks the candidate
before recording it. Missing referenced evidence permits a later retry.
No reservation or effects certificate for that transaction can form while
a required obligation is unresolved or invalid under the common evidence
store and fault assumptions.

### What Lean proves

[WitnessQuorum](../../lean-cbcl/LeanCbcl/WitnessQuorum.lean) composes the
grounded witness evaluator with the multi-parent quorum-budget protocol.
An execution can interleave evidence deliveries with protocol steps.
For a committee of `3f + 1`, at most `f` positions may vote arbitrarily.
A certificate needs `2f + 1` distinct voters.

| Result | Guarantee |
|---|---|
| `register_then_vote_iff`, `split_execute_eq` | For an honest reservation, separate checks at context creation, registration and voting give the combined decision. The two executable models agree on rejection and the entire resulting state for every finite command script at a fixed store. |
| `replay_run`, `erase_run` | Moving consistent evidence deliveries to the start preserves the run. Removing the gate gives a legal run of the original protocol with the same state. |
| `operation_admissible`, `final_admissible`, `blocked` | Both certificates imply ordinary authorization and satisfaction of the cast, opener and operation obligations. The proof extracts an honest reservation voter by quorum intersection. |
| `final_content` | For a content-bound predicate, finality implies the existence of supplied evidence accepted on the proposal's own selected fields and challenge. |
| `step_composition`, `competing_spends`, `no_final_cancel` | A step leaves balances unchanged or applies one funded, authorized transaction. Two spends exceeding initial funds plus final credits cannot both finalize. Cancellation and finality exclude each other. |
| `conservation`, `both_bounds` | If each authorized operation balances its debits and credits on the chosen coordinates, their total stays constant. For a capped counter, the sum of initial rights and headroom must equal ceiling minus floor. |

The proof assumes a finite transaction catalogue with correctly bound
identities, effects and grounded rules, fixed profiles, immutable evidence,
authenticated votes and durable nonforking journals. Each local store can be
extended to the common replay store. A reader without all the dependencies
can still see `Unknown`. A valid profile verdict establishes the profile's
decision. The real-world truth of a claim depends on the profile and trust
policy. The model covers the concurrent budget phase. It makes no claim about
progress, network delivery or the separate account-owned handoff.

### Checking Rust against Lean

Run these commands from the repository root.

```sh
make proof
cargo test -p cbcl-parser --test quorum_runtime --locked witness_quorum -- --include-ignored
```

The [Lean oracle](../../lean-cbcl/WitnessQuorumOracle.lean) evaluates all
54 combinations of ordinary authorization and three verdicts at each scope.
The [Rust comparison](../../crates/cbcl-parser/tests/quorum_runtime/witness_quorum.rs)
uses the real context, authoring, registration, journal and voting APIs with
test signatures and a deterministic fixture profile. It also compares 102
steps across 18 scenarios, including delayed evidence, competing payments,
minting, burning, cancellation, release and replay. Three honest validators
vote and the fourth stays silent. The comparison checks the command outcome,
verdict, reservation, effects and cancellation certificates, rights and
headroom, and recovers a validator after each step. These tests exercise the
Rust implementation on concrete inputs. The universal equivalence theorem
ranges over the two Lean transition functions.

## Typed thread bindings

A treasury can require one exact accreditation policy while allowing different registries to run it. Three decisions belong to different parts of the protocol.

| Form | What it selects | When |
|---|---|---|
| `threads` | The full hash of the required source dialect | Before signing the consuming dialect |
| `with-threads` | One authenticated nomination under that dialect | At the consuming thread's root |
| `at` | A historical state projection of that instance | At a fixed cut or a cut named in the signed act |

In the [treasury source](../../crates/cbcl-spindle/examples/thread-treasury.cbcl), `registry` is a local alias and `accreditation` names an earlier [definition](../../crates/cbcl-spindle/examples/accreditation.cbcl).

```lisp
(threads (registry accreditation))
```

The canonical declaration for that example is

```lisp
(threads (registry f1220718ee0733f5a1760578d9b89ea129cf9484c7ab3ea7f0afb1e6ba2ce792032f4))
```

The pin is the SHA2-256 multihash of the [signable dialect bytes](canonical-encoding.md), including the source's name and any upstream pins. Use `canonical::dialect_hash`. The R7 self-address from `canonical::dialect_name` uses an empty name slot. Both take the form `f1220` followed by 64 lowercase hex digits. Run this command from the repository root to print the full pin of each installed definition.

```sh
(
  printf '(dialects\n'
  cat crates/cbcl-spindle/examples/accreditation.cbcl
  cat crates/cbcl-spindle/examples/thread-treasury.cbcl
  printf ')\n'
) | cargo run --locked -q -p cbcl-cli -- verify
```

A declaration has one to 32 unique aliases. For each source name, `parse_and_install_dialect` searches earlier definitions in the bundle. `parse_dialect_with_registry` uses an existing installation. Every match must have a verified hash and all matches must agree. Missing, forward and ambiguous names fail before signing. Use the exact pin to disambiguate. A standalone definition requires pins. Strings and symbols starting with `f1220` must be exact pins. Both spellings produce the same signed symbol.

To distribute the bundle's final definition, use `define_text_str`. It replaces the source names with pins. A recipient can verify the thread references without the author's name registry. A changed source definition changes the consuming dialect's hash when recompiled.

**Upgrading earlier drafts** — Recompile and sign any dialect that previously signed symbolic thread types. Reissue the affected roots and presentations. Preserve the old verifier and artifacts for existing transcripts. The encoding of explicit pins and dialects without thread declarations is unchanged.

At nomination, put the bindings outside the cast. The addresses below are abbreviated. The string beside `registry` is the canonical address of the source nomination. The string beside `:dialect` is the receiving dialect's hash.

```lisp
(with-threads ((registry "f1220…registry-root"))
  (with-roles ((issuer @alice) (holder @bob))
    :dialect "f1220…treasury-dialect"
    (signed @alice (hello :thread "coin" :caused-by begin))))
```

The source cast must also enforce the intended authority. The [accreditation example](../../crates/cbcl-spindle/examples/accreditation.cbcl) requires the registrar to be `@bank`.

The implementation uses authenticated, role-bearing roots. Each declared alias must appear exactly once. The receiver rejects missing, extra, repeated, misplaced or malformed bindings. A source reference uses the full address of a sealed nomination, including any upstream bindings. A transport label such as `"registry-42"` cannot identify the source. Changing a binding changes the instance address and the cast's proposal challenge. Existing dialects with no thread declarations retain their encoding.

### Supplying roots and reading state

Construct each `AdmissionMonitor` with a gate that authenticates the entire envelope and returns the canonical state address. A source monitor can export its authenticated nomination before all dependencies arrive. The consuming monitor rechecks the source's own witness obligations against its evidence and installed profiles. Provide every reachable nomination, including transitive dependencies. The order of delivery is immaterial.

```rust
treasury.provide_thread(registry.thread_root()?)?;
let root_events = treasury.drain_ready();
```

For standalone and quorum replay use `Evidence::insert_thread`. The verifier checks the authenticated source's dialect against the signed pin on each edge. Missing evidence yields `Unknown`. A different dialect, even one with the same name, or a failed required obligation yields `Invalid`. If the treasury root is pending, its descendants wait too. Only the reachable closure is checked. Shared dependencies are evaluated once per traversal. The limit is 256 distinct roots including the receiver and unresolved addresses.

The host can inspect the sealed names using `BoundThreads`. Both kinds of verifier receive [named inputs](#binding-language-inputs) instead. Only aliases declared by the consuming dialect are available. These operations do no network I/O. A root reference establishes identity. A state read additionally requires an exact historical cut. After admitting the source messages, the host can export a projection.

```rust
let cut = registry.thread_snapshot("issuers")?;
let pin = cut.pin().to_owned();
treasury.provide_snapshot(&pin, cut)?;
let events = treasury.drain_ready();
```

A monitor folds its accepted messages only. Use the state convention for addresses, including the full sealed root and the simple-message address of each later act. A raw `state_snapshot` is sufficient for the legacy pinned set API below. It cannot attest monitor admission for a thread read. Only a monitor can attach that provenance. A verifier can reproduce it by authenticating and replaying the source transcript.

### Spindle across threads

The [registry](../../crates/cbcl-spindle/examples/accreditation.cbcl) declares the type once. A registrar supplies `:who @alice`.

```lisp
(shape accredit (require :who agent-key))
(state (issuers (set-union accredit :who)))
```

The [treasury example](../../crates/cbcl-spindle/examples/thread-treasury.cbcl) checks an issuer against the set of accreditations in the bound registry. The local name `registry`, source field `issuers` and choice of selector are all part of the signed policy.

```lisp
(threads (registry accreditation))
(theory mint-policy
  (lang spindle
    :pin "f1220dea6a063d1863a337581a4c9e686c4ed85da37d4828810264d7aabe45797cf32"
    :fuel 20000000
    (from (thread registry issuers (at :cut)) accredited)
    (normally permit (accredited ?holder) (may (mint ?holder)))))

(witness mint
  (mint-policy (may (mint ?sender))))
```

The mint specifies `:cut "f1220…snapshot" :witness ()`. The verifier checks the projection's root, source dialect, field and pin. The Spindle adapter maps the `Value::AgentKey` for `@alice` to the fact `(accredited @alice)`. A registry storing `"@alice"` as text cannot supply this fact. An unavailable projection keeps the query pending. A supplied projection from another field or thread fails even if it has the same members.

**Every `(at …)` read is historical.** There is no implicit latest cut. A signer allowed to choose the cut can present an earlier state from before a suspension. To require a fresh decision for this proposal, combine the historical claim with a separate predicate checking an authority's signed authorisation bound to the proposal challenge. The issuing authority must enforce its own freshness and replay policy.

In this example, membership in a grow-only set establishes that accreditation occurred. It cannot establish current eligibility. For a specific decision point the policy can require an exact digest, for example `(thread registry issuers (at "f1220…snapshot"))`. Neither form establishes freshness, quorum finality or the absence of later revocations. No live registry is consulted during replay.

[WitnessState.lean](../../lean-cbcl/LeanCbcl/WitnessState.lean) proves key extraction, typed conversion and exact membership for the source `set-union`. It assumes a faithful enumeration of the admitted state and checks provenance before applying the language judgement. [The Rust comparison](../../crates/cbcl-spindle/tests/language.rs) runs the real adapter and engine against [a Lean oracle](../../lean-cbcl/WitnessStateOracle.lean) on 384 cases. These cover four element types, eight selections including empty sets and repeated keys, three predicate sorts, a direct fact or a rule, and a missing or supplied cut. The comparison tests the implementation over these cases. It does not verify compiled machine code.

### Well-founded verification

[ThreadPins.lean](../../lean-cbcl/LeanCbcl/ThreadPins.lean) proves that resolution requires unanimous verified pins, is independent of the order of matching definitions and gives the same signed row as a literal pin. An accepted edge agrees with every matching definition used at signing. The model assumes parsing, hashing and source authentication. The [Rust integration test](../../crates/cbcl-parser/tests/threads.rs) compares installation and admission with a [live Lean oracle](../../lean-cbcl/ThreadPinsOracle.lean) across 144 cases. Separate Rust tests compare the signing bytes and reload the exported definition in a fresh registry.

The [Lean model](../../lean-cbcl/LeanCbcl/Threads.lean) specifies acceptance by accessibility of the required dependency relation and successful checks at every reachable vertex. A digest describing the subject of a claim is data. An edge represents reliance on an established verification result.

The [Rust evaluator](../../crates/cbcl-witness/src/threads/graph.rs) starts with a vector of `Invalid` verdicts. Each round recomputes each vertex from its local check and the previous round's required children. After as many rounds as vertices, every acyclic path has been covered. Unavailable roots are explicit `Unknown` leaves. A reachable cycle can never justify itself. The algorithm has no recursive host callbacks for resolving the graph.

`native_iff` proves both acceptance and non-rejection equivalent to this specification on every finite indexed graph. `well_founded_acts` extends the result to any combination of earlier accepted local predecessors and evidence in a directly bound thread. Admission indices decrease along local edges. Structural dependencies decrease along external edges. The proof needs no global clock. The [live comparison](../../lean-cbcl/ThreadsOracle.lean) exercises all 13,974 directed graphs with one to three vertices and all local verdict assignments, including self-loops. Rust also checks a 256-vertex chain and cycle.

The proof assumes a faithful graph, authenticated immutable records, correct local admission and fixed verifier semantics. Typed syntax, graph construction, the compiler and transport authentication remain implementation boundaries. Run the following commands from the workspace root.

```sh
make proof
cargo test --locked -p cbcl-witness --lib threads::graph -- --include-ignored
cargo test --locked -p cbcl-parser --test threads -- --include-ignored
cargo test --locked -p cbcl-spindle --test threads
cargo test --locked -p cbcl-spindle --test language typed_state -- --include-ignored
```

## Sets from another thread

A governing dialect can define `(state (universities (values accredit :org)))`. For this register, include `:replaces ()` on an accreditation that supersedes no prior act. A reader authenticates and admits the source history under its own pinned dialect. Call `cbcl_witness::state_snapshot(&source, "season", &accepted, "universities")` on the resulting acts. This helper takes the same trusted accepted-history input as `state::fold`. It checks identities, thread, duplicates and causal closure. The host remains responsible for authentication, source admission and any completeness or freshness policy.

The receiving dialect declares `(set universities (snapshot "f1220…"))` with the returned snapshot pin. The projection commits to the source dialect hash, thread, field, sorted act addresses with authenticated signers and the resulting scalar members. The source dialect binds the element type even when the set is empty. Scalar projections preserve agent keys, strings, booleans, signed 64-bit integers, floats and decimals. Replay the source acts to provide a typed snapshot. An unverified list of names cannot be inserted as a snapshot. Later source changes require a new pin. This mechanism makes no claim about the latest registry state.

For example, suppose an independent registry records suspended keys in the set-valued field `suspensions` of thread `season`. The treasury can give the suspension rule priority over an otherwise valid permission. The pin below is abbreviated.

```lisp
(set frozen (snapshot "f1220…"))
(theory mint-policy
  (lang spindle
    :pin "f1220dea6a063d1863a337581a4c9e686c4ed85da37d4828810264d7aabe45797cf32"
    :fuel 20000000
    (given (accredited @alice))
    (from frozen suspended)
    (normally permit (accredited ?h) (may (mint ?h)))
    (normally freeze (suspended ?h) (forbidden (mint ?h)))
    (prefer freeze permit)))

(witness mint
  (mint-policy (may (mint ?sender))))
```

Each verifier needs the source history or an independently replayed snapshot. The consumer's signed dialect supplies `expected_pin`. The [suspension test](../../crates/cbcl-spindle/tests/language.rs) exercises both the original snapshot and a later suspension.

```rust
let frozen = cbcl_witness::state_snapshot(&registry, "season", &accepted, "suspensions")?;
monitor.provide_snapshot(expected_pin, frozen)?;
let events = monitor.drain_ready();
```

Missing data yields `Unknown`. Supplying a later snapshot under the earlier pin fails. Once the correct snapshot arrives, the reader can decide whether Alice was suspended at the chosen point. A pin identifies a projection by its contents. Source discovery and transport belong to the host. This interface currently exposes set-valued fields only.

## W3C researcher profile

The [same-key act profile](#require-a-credential-for-each-review) uses `w3c-researcher-same-key-v1` with Wasm ABI v2. The actor signs the review and credential reference directly. The profile-specific name and execution ABI have independent versions.

The separate [cbcl-vc adapter](../../crates/cbcl-vc/guest/src/lib.rs) implements the closed `w3c-researcher-jwt-v1` example using [W3C VC 2.0](https://www.w3.org/TR/vc-data-model-2.0/) and [VC JOSE](https://www.w3.org/TR/vc-jose-cose/). Run `cargo test -p cbcl-vc --test peer_review` for [working signatures and negative cases](../../crates/cbcl-vc/tests/peer_review.rs). The fixture keys are public test material.

The holder signs a compact `vp+jwt` with a presentation ID of `urn:cbcl:witness:<challenge>`. Its sole enveloped credential contains a compact `vc+jwt` signed by an accepted issuer. Both use EdDSA with Ed25519 did:key verification methods. The credential binds the holder, CBCL key, accreditation and organisation. The profile checks the dialect's fixed RFC 3339 instant in the half-open interval from `validFrom` to `validUntil`. It rejects extra fields, including status or revocation mechanisms it cannot evaluate. It supports only the schema in the example. It performs no DID lookup, JSON-LD retrieval or live status check. Every transcript reader can see the disclosed claims.

## Machine-checked guarantees

[WitnessGate.lean](../../lean-cbcl/LeanCbcl/WitnessGate.lean) checks
dispatch independently of any policy language. It proves plain protocols
preserve their ordinary verdict, malformed envelopes reject, and a required
check can admit only with a valid ordinary result and a valid verifier reply.

[WitnessBoundary.lean](../../lean-cbcl/LeanCbcl/WitnessBoundary.lean)
reconnects that gate to the grounded reference evaluator. Two interpreters
are interchangeable on every prepared request exactly when they agree on
both satisfaction and refutation. Agreement on successes alone could turn
a permanent rejection into an indefinite wait. The proofs also cover
stable terminal decisions under consistent extension and replay with
reordered or duplicated evidence.

The [Rust test](../../crates/cbcl-parser/tests/witness_boundary.rs)
compares dispatch and reference admission to the
[executable Lean model](../../lean-cbcl/WitnessBoundaryOracle.lean) on 45
cases with and without the parser's reference policy feature. The Lean
theorems quantify over grounded requests. The Rust comparisons exercise
the implementation on these cases and do not prove its compiler or host.

```sh
cargo test --locked -p cbcl-parser --test witness_boundary -- --include-ignored
cargo test --locked -p cbcl-parser --no-default-features --test witness_boundary -- --include-ignored
```

The Lean model starts with a parsed, authenticated proposal and a fixed dialect. A *grounded rule* has its roster, scalar checks, policy inputs and resource checks resolved. Profile implementations are fixed, deterministic functions. The following theorems hold for all inputs in that model.

| Question | Theorem and guarantee |
| --- | --- |
| What can a predicate read? | [`select_iff` and `attachment_irrelevant`](../../lean-cbcl/LeanCbcl/Witness.lean) establish where a selected value came from for unique, permitted fields. Adding the evidence pair leaves the proposal unchanged. |
| What settles a rule? | `valid_iff`, `invalid_iff` and `unknown_iff` characterize satisfaction, refutation and the absence of either. A single failed conjunct refutes an `all`. Refuting an `any` requires refuting every branch. |
| Can evidence change a decision? | `replay_mono` and `terminal_stable` show that filling gaps in an immutable store can resolve uncertainty and preserves both terminal results. `local_agreement` requires agreement only on direct references of the grounded rule. [`delivery_independent`](../../lean-cbcl/LeanCbcl/WitnessAdmission.lean) also permits reordered and repeated deliveries of consistent objects. |
| What does acceptance establish? | `admission_iff` requires ordinary verification and both applicable witness scopes. `bindContent_iff` recovers the selected arguments and the actual supplied proof. `admitted_claim` lifts a profile's soundness theorem to an admission guarantee about those arguments, that challenge and that proof. |
| What does peer review establish? | `review_iff` requires two reviewers, distinct keys, distinct approved affiliations and a successful check for each participant's key and claimed affiliation. The credential verifier supplies each external check. |
| What does a route receipt establish? | [`check_sound` and `output_unique`](../../lean-cbcl/LeanCbcl/RouteCertificate.lean) establish that the claimed cost is attainable, bounds every competing walk from below and is unique. `Routes.admitted_optimal` applies `admitted_claim` to the graph and output selected from the proposal. |

The trust boundary includes parsing, resource limits, wire encoding, signature verification, source history selection and external verifier implementations. A reader must agree on inputs such as pinned snapshots used inside a verifier. `changed_input_rejects` assumes the digest binds the two proposals under comparison. The route checker reasons about natural numbers after decoding. Rust also checks integer ranges and accumulation overflow.

Run the proof build, linter, axiom audit and the [Rust comparison](../../crates/cbcl-parser/examples/proof_carrying_act/oracle.rs) from the repository root.

```sh
make proof
cargo test -p cbcl-parser --example proof_carrying_act --locked -- --include-ignored
```

The [Lean case generator](../../lean-cbcl/WitnessOracle.lean) varies the graph, answer, vertex labels, path and evidence delivery mode across 540 cases. Rust independently parses and authenticates each act and checks admission. Each side constructs its own challenge. This comparison tests verdict agreement on these cases. A general proof of Rust equivalence and cryptographic correctness remains outside the model.

## DCFL preservation and Rust equivalence

A reader can determine the **shape** of a witness with one deterministic pushdown automaton (DPDA). This makes the structural language deterministic context-free (DCFL). For example, the recogniser can decide that `(researcher (key p))` is a call. The installer still has to find the declaration. For a predicate it checks the arity and resolves `p`. For a theory the whole `(key p)` form is an adapter proposition. Establishing the credential's authenticity is a separate step.

### Which languages are covered?

| Language | Lean certificate | Scope |
| --- | --- | --- |
| Witness syntax | [`witnessGrammarDCFL`](../../lean-cbcl/LeanCbcl/WitnessSyntax.lean) | One declaration, obligation or evidence attachment. Includes malformed token words and arbitrarily nested lists. |
| Installed messages | [`witnessInstallationDCFL`](../../lean-cbcl/LeanCbcl/WitnessInstalled.lean) | Raw Unicode-scalar input under the SPEC-018 lexical rules, after any finite sequence of witness-bearing packages. Also covers standalone witness entry points. |
| Arrival-order traces | [`witnessTraceRegular` and `witnessTraceDCFL`](../../lean-cbcl/LeanCbcl/WitnessTrace.lean) | R6 causal traces with witness checks on each authenticated act. |
| Completed stores | `witnessStoreRegular` and `witnessStoreDCFL` | R6 replay against the complete set of verbs, with the same local checks. |

For installed messages, the machine saves both the message and witness summaries on the **same stack** when a list opens. Closing the list updates both summaries. The surrounding context determines whether the list is an attachment, a nested message or opaque content. For example, `(tell :field :witness)` uses the keyword as a value. In `(tell :witness ())` it introduces evidence. An exact spelling added for lexical recognition grants no permission to invoke a new performative. The proof treats a package as the installed names paired with its witness clauses. `installation_equivalence` allows either structural recogniser for the entire sequence under an identical host policy.

The trace proof is over **abstract acts**, with one input letter per act, using R6's existing name abstraction for causal checks. `witnessLocality` and `witnessTraceLocality` show that agreement on the referenced objects suffices when policy, grounding and profile inputs are fixed. One Boolean flag records whether all letters so far passed. Pairing that flag with the existing protocol automaton preserves its finite state space. A new evidence store can be used for another replay. These results assume a fixed cast, pinned snapshots, deterministic profiles and an immutable store for each run. They exclude checks that inspect the evolving trace, consult a live clock or change their own policy.

### What connects Rust and Lean?

The structural grammar accepts a single symbol-headed question or a sequence of predicate terms. The declaration selects which interpretation is legal at installation. Installation checks the `semantics` header and the arity, names and selectors of `from`. The DCFL theorem concerns structural recognition. Execution terminates by fuel descent, independently of the guest's language class. The [Rust recogniser](../../crates/cbcl-witness/src/syntax.rs) runs on bounded syntax trees before declaration binding and evidence evaluation. It reads the [same matrix](../../crates/cbcl-witness/src/grammar.table) and [symbol spellings](../../crates/cbcl-witness/src/heads.in) as Lean. Each row describes the state after a sequence of siblings. A nested list starts at row zero and returns a child state to its parent.

1. [`table_correct`](../../lean-cbcl/LeanCbcl/WitnessTable.lean) checks all 82 rows with kernel reduction. Each row contains an acceptance mask, 28 atom transitions and 82 completed-list transitions. Every one of the 9,020 transitions stays in bounds and implements the specified update.
2. [`rustGrammarEquivalence`](../../lean-cbcl/LeanCbcl/WitnessRefinement.lean) lifts those finite checks by induction to **every finite parsed forest**. The model of the table traversal and the pushdown recogniser agree for each entry point.
3. `raw_table_equivalence` connects the scalar recogniser to the table whenever the front ends produce the same classified forest. Rust tests exercise each transition with concrete trees and compare 147 text fixtures through the parser and admission paths. These checks supplement the separate 540 computation cases.
4. [`lower_correct` and `verdict_equivalence`](../../lean-cbcl/LeanCbcl/WitnessSurface.lean) relate source selectors on an authenticated proposal with unique fields to reads on the canonical projection. The relation holds for every evidence store after the scope, arity and resource checks. [Rust](../../crates/cbcl-parser/tests/witness_boundary.rs) compares canonical bytes and verdicts against [243 live Lean cases](../../lean-cbcl/WitnessSurfaceOracle.lean), including keyword literals, absent fields and a distinct application field named `:claimed-signer`.
5. [Keyword classification](../../lean-cbcl/LeanCbcl/Keyword.lean) characterises application names for all strings. The [selector proofs](../../lean-cbcl/LeanCbcl/Witness.lean) rule out bookkeeping reads even on a forged projection. [Rust](../../crates/cbcl-parser/tests/witness.rs) checks installation, authoring, message recognition and selector behaviour against the [live keyword oracle](../../lean-cbcl/KeywordOracle.lean) for every reserved name and a sample of application names.

The trusted boundary includes Rust execution of byte indexing, symbol comparison and tree traversal. Lexical agreement is an explicit premise. The SPEC-018 lexer covers signed integer syntax. The Rust structural classifier groups its additional floating-point and decimal atoms with other scalar literals. The proof does not establish general lexer, compiler, resource-limit, binding, verifier or cryptographic equivalence.

### Reproducing the checks

Run from the repository root.

```sh
make proof
cargo test -p cbcl-witness --lib --locked syntax::tests -- --include-ignored
cargo test -p cbcl-parser --test witness --locked -- --include-ignored
cargo test -p cbcl-parser --example proof_carrying_act --locked -- --include-ignored
```

After changing the productions, rebuild `LeanCbcl.WitnessSyntax` and run [the generator](../../lean-cbcl/WitnessTables.lean) from `lean-cbcl/`. The default output is the matrix. `--heads` prints the Rust symbol array, `--states` prints the row interpretation, and `--check` checks both production files. If the reachable state set changes, update the decoder, table dimensions and row checks together. The proof checks each cell independently of the generation algorithm.
