# Witnesses

A signature identifies the author. `:caused-by` identifies the predecessors. `:witness` carries evidence for one additional check that the dialect requires.

The dialect defines the witness policy. Its `protocol` clause specifies causal order. A `witness` clause names the target and combines checks. Each `lang` call pins the implementation and supplies its policy. The act supplies the evidence. A participant with the pinned packages can replay those checks locally.

Try [Witness Lab](../../crates/cbcl-vc/README.md#try-witness-lab-in-a-browser) to change the journal policy and replay a signed review with different verifier packages available.

## Require a credential for each review

This journal requires a reviewer to present an issuer-signed credential. The reviewer signs the review using the key named by that credential.

```cbcl
(define journal (cbcl) @publisher
  (roles (editor reviewer))
  (extend review (decision) :from reviewer :to editor
    (tell @editor decision))
  (shape review (require :organisation string))
  (protocol (then begin review))

  (witness review
    (lang w3c-researcher-same-key-v1
      :pin "f1220893719cdba48e2700a5a6f3b35c00243653605e37dd8ee6281d962ef64b8c587"
      (verify
        (issuer "did:key:z6MkmNL6xksdEJENGk9Z1qqGsY5njKQdjU1UhnUEUvWyQUVX")
        (at "2026-07-01T00:00:00Z")))))
```

CBCL reads `review` as the target, `w3c-researcher-same-key-v1` as the verifier name and `:pin` as its exact identity. The language takes exactly one `verify` call with two arguments in order. `issuer` names the trusted Ed25519 `did:key`. `at` is the RFC 3339 eligibility instant. The host supplies the signer, act and credential implicitly. The entire declaration is part of the [signed dialect](canonical-encoding.md).

1. The editor nominates an editor and reviewer with `with-roles` and pins the journal dialect using `:dialect`. The host authenticates the whole nomination.
2. The reviewer attaches the compact VC directly as `:witness "ey…"`. Their signature covers the credential, decision, organisation, thread and predecessor.
3. Each reader authenticates that envelope, checks roles, shape and causality, then checks the credential with the pinned verifier. A reader can do this offline with the authenticated history, dialect, trust anchors and verifier package.

The [same-key verifier](../../crates/cbcl-vc/guest/examples/same_key.rs) verifies the issuer's Ed25519 signature, the authorised issuer, accreditation, organisation and fixed eligibility instant. Its closed credential format requires `credentialSubject.id` to be `did:key:<multibase>` for the authenticated `@<multibase>` reviewer. The act signature proves possession. No separate presentation or `cbclKey` claim is needed.

This profile accepts a fixed credential format. Every recipient of the act can read the attached credential.

### What time does a verifier use?

Both researcher profiles take `at` from the signed policy. The host supplies no clock in `Request`. The Wasm guest has no clock or network imports. During `check` the guest parses the RFC 3339 instant. During `verify` it also authenticates the issuer's credential and tests `validFrom ≤ at < validUntil`. The [Lean model](../../lean-cbcl/LeanCbcl/SameKey.lean) uses decoded instants. The [replay cases](../../lean-cbcl/SameKeyOracle.lean) cover both boundaries and equivalent UTC offsets.

In the journal, a credential whose validity interval covers 1 July 2026 can still qualify for a review signed in 2028. This policy checks the interval asserted by the issuer. It establishes neither the actual signing time nor current revocation status. Changing `at` changes the dialect hash. An actor's timestamp or hybrid logical clock alone cannot establish trusted wall time.

A different verifier could require a time authority's signed receipt over the proposal challenge and the credential digest, then check the credential at the attested instant. It would need to verify both bindings. Separate `and` children cannot inspect each other's evidence. A receipt attests to a particular observation. Enforcing a deadline on actual delivery also requires a trusted observer of delivery. The bundled profiles implement only the fixed instant.

### Inspect the journal policy

Use the [example](../../crates/cbcl-vc/examples/credentialed_review/main.rs) to inspect the pinned module before receiving any review. These operations use the installed `review` target. Keep them outside the signed witness declaration.

```cbcl
(lang w3c-researcher-same-key-v1 (describe))
(lang w3c-researcher-same-key-v1 (describe verify))
(lang w3c-researcher-same-key-v1 (check))
```

`describe` lists the operations and the topics `issuer`, `at`, `organisation`, `signer` and `witness`. `check` validates act scope, the exact call, the issuer key, the instant and known field types. For example, a declared integer `:organisation` is an error. An unconstrained field still has to be a string on the actual review. The inspector has no credential and cannot decide whether a reviewer qualifies.

Run these from the repository root. The first command prints the package's explanation of `verify`. The second returns `(ok)`. The last replays the [signed golden vectors](../../crates/cbcl-vc/vectors/credentialed-review.json) through admission.

```sh
cargo run --locked -p cbcl-vc --example credentialed_review -- '(lang w3c-researcher-same-key-v1 (describe verify))'
cargo run --locked -p cbcl-vc --example credentialed_review -- '(lang w3c-researcher-same-key-v1 (check))'
cargo run --locked -p cbcl-vc --example credentialed_review
```

A fresh signature can reuse the credential on a changed decision. Reusing the old signature fails authentication. Signing with a different subject's credential fails the witness check.

## Witness expressions

A target is `cast` for the opening nomination or the name of an act. A cast requires roles. Each target can have one signed expression.

```text
(witness target expression)

expression = (lang name :pin "digest" policy ...)
           | (and expression ...)
           | (or expression ...)
```

Each group needs at least one operand. Groups can nest. A `lang` call ends CBCL's interpretation of the expression. The name is a symbol. The digest is a string with `f1220` followed by 64 lowercase hexadecimal digits. The verifier owns the zero or more policy forms after the digest, including any internal use of `and` or `or`.

The [grammar](../cbcl-grammar.abnf) keeps `all` and `any` for causal prerequisites in `protocol`. There is no witness negation. Installation checks every branch for valid framing, pins, limits and unique targets. It never runs a verifier.

## Combining verifiers

The [composed journal](../../crates/cbcl-vc/examples/composed-review.cbcl) requires the reviewer's organisation to be on the panel **and** a credential from **either** approved issuer. Spindle checks the signed `:organisation` field. The two credential calls use the same implementation with different issuer arguments. A valid credential must bind that organisation to the act signer.

```cbcl
(define journal (cbcl) @publisher
  (roles (editor reviewer))
  (extend review (decision) :from reviewer :to editor
    (tell @editor decision))
  (shape review (require :organisation string))
  (protocol (then begin review))

  (witness review
    (and
      (lang spindle
        :pin "f1220d3851d4e7b5f6ba383ea86899c780603de311869714880232405d87bcff88c54"
        (verify
          (predicate panel ((organisation string)))
          (given (panel "Sydney"))
          (panel ?organisation)))
      (or
        (lang w3c-researcher-same-key-v1
          :pin "f1220893719cdba48e2700a5a6f3b35c00243653605e37dd8ee6281d962ef64b8c587"
          (verify
            (issuer "did:key:z6MkmNL6xksdEJENGk9Z1qqGsY5njKQdjU1UhnUEUvWyQUVX")
            (at "2026-07-01T00:00:00Z")))
        (lang w3c-researcher-same-key-v1
          :pin "f1220893719cdba48e2700a5a6f3b35c00243653605e37dd8ee6281d962ef64b8c587"
          (verify
            (issuer "did:key:z6MkqkvU4fDR9KkZHacVgTqDKwWkcAXJY2TfKsYnpm7G4KYr")
            (at "2026-07-01T00:00:00Z")))))))
```

### Attach evidence

Use one `:witness` on the inner simple act, or after `:dialect` on the outer `with-roles` for a cast. A single `lang` takes its ordinary evidence value. For each group, write a list with **one entry per child, in declaration order**, even for `or`. The complete attachment is signed.

For the journal above, a reviewer with the second issuer's credential sends `:witness (() (() "…"))`, replacing the ellipsis with the compact credential. The first `()` is Spindle's empty proof. The nested pair belongs to `or`. The first credential verifier rejects `()` and the second checks the supplied string. An empty list is ordinary evidence whose meaning belongs to the verifier. It never instructs CBCL to skip a check.

Every leaf receives the same authenticated context and proposal challenge for that target, plus its own policy and evidence. The host checks the entire list structure before evaluating the target. A missing or extra slot anywhere invalidates the attachment, including inside a branch that evaluation could skip.

Run the [signed example](../../crates/cbcl-vc/examples/credentialed_review/vectors.rs) to check both issuers, swapped credentials, missing packages, malformed lists and tampered evidence.

```sh
cargo test --locked -p cbcl-vc --example credentialed_review composed_review
```

### Combine verdicts

| Group | Valid | Invalid | Unknown |
| --- | --- | --- | --- |
| `and` | Every child is valid | At least one child is invalid | Otherwise |
| `or` | At least one child is valid | Every child is invalid | Otherwise |

Evaluation proceeds left to right. An invalid conjunct or valid alternative settles its group. Unknown never settles a group by itself. For example, a valid panel decision and one valid credential suffice even when the other credential check is unknown. An invalid panel decision rejects the review regardless of the credentials.

If the root has both cast and act checks, both expressions must pass. Ordinary authentication, role and causal checks always apply. Later acts rely on the accepted nomination.

## Admission and replay

Two participants can replay the same signed messages at different times. They need the same dialect, authenticated context and causal history, and the exact packages named by the applicable pins. Distribute those packages with the dialect so a participant can verify offline. The [signed journal test](../../crates/cbcl-vc/examples/credentialed_review/vectors.rs) replays each review with two independent monitors, different package order and an extra unrelated verifier.

Without any verifier installed, a well-formed guarded review in this example stays pending. Each call returns `unknown`. Replay the same messages when the packages arrive. The reviewer need not sign again. A malformed attachment can already be rejected without running any code from a package.

| Condition | Result |
| --- | --- |
| No applicable check | Ordinary admission |
| Required attachment missing, duplicated, oversized or structurally malformed | Invalid |
| Exact verifier unavailable | Unknown for that leaf |
| Verifier returns a verdict | Use that verdict for its leaf |
| Metered verifier traps or exceeds its budget | Invalid for that leaf |

Only a valid act can contribute to state, authorize a successor or pass the [quorum registration gate](quorum-runtime.md#witness-admission). An invalid ordinary check or target rejects admission even when another target is unknown. A pending act has no effect. If a package is missing, obtain the exact version and replay the signed input. A verifier can also return `Unknown` for an inconclusive judgement.

In a guarded dialect `:witness` is reserved for applicable checks. In a plain dialect it can still be an ordinary application field. `:signer` is reserved on simple messages. An application-supplied `:sender` is routing metadata.

## Choosing a verifier

Authenticate the whole envelope, including any outer nomination and both attachments. A `signed` wrapper by itself only identifies the claimed key. Use `cbcl_core::admission::AdmissionMonitor::with_verifier` or `cbcl_parser::state_exports::admit_with_verifier` on already authenticated inputs. The default path leaves calls pending when the verifier is unavailable.

Implement `cbcl_core::witness::Verifier` for a trusted native verifier, or enable the `runtime` feature of `cbcl-witness-wasm` and supply a `LanguageModule` or `Modules(&[panel, credentials])` for several installed packages. The [request](../../crates/cbcl-core/src/witness/mod.rs) contains the language name, pin, policy, scope, authenticated signer, witness-free simple message, sealed cast, proposal challenge and one evidence value. Native implementations are responsible for exact pin selection, determinism, termination and isolation. The Wasm runner checks the pin before execution. Use `LanguageModule::explain` for a local reason when a guest provides one.

Use `witness::statement` to construct a challenge before collecting a proposal-specific proof. The challenge binds the dialect hash, scope, signer, cast bindings or root address, and witness-free act. A role-free opener uses `begin`. This avoids circular commitments. The final signature covers the attachment too. A verifier decides whether the proof is reusable or tied to this particular challenge.

## Language entry points

Each `lang` declaration identifies one dependency by language name and exact pin. There is no separate dependency list. Hosts can enumerate the expression for each target through `cbcl_core::witness::obligations` and its `leaves()` iterator, cache packages by pin and replay a pending act after obtaining its package. See the [Rust host example](../../docs/guide/rust-host.md#inspect-a-witness-before-receiving-a-message).

The host supplies a different typed context for each operation. A caller cannot supply the context as an extra argument in the policy.

| Operation | Implicit input | Result |
| --- | --- | --- |
| `describe` | `DescribeContext` with the selected language name and pin | A list of topics and explanations, or one topic |
| `check` | `CheckContext` with the language, dialect name, target and field constraints, plus the signed policy | `(ok)` or a diagnostic |
| `verify` | `Request` with the signed policy, scope, authenticated signer, typed act, cast, proposal challenge and evidence | `valid`, `invalid` or `unknown` |

For an installed dialect, select an act such as `mint` or the `cast` target and ask the package directly.

```cbcl
(lang spindle (describe))
(lang spindle (describe may))
(lang spindle (check))
```

The [inspection API](../../crates/cbcl-witness-wasm/src/runtime/inspect.rs) takes the pin and policy from that target. A module checks every matching occurrence of its pin, including repeated calls with different arguments. The `inspect` form also selects by language name. Check each required module for full coverage. `describe` receives no policy. `check` gets the policy without live data. Both run in fresh, metered stores. Neither can execute a verification through the host or affect admission. The package authors provide the help text. A pin fixes those bytes without establishing that the text accurately describes the implementation.

Only `verify` receives the authenticated request. The host invokes it during admission and replay, even if nobody previously called `check`. A failed or unavailable inspection does not change the verdict. The signed witness must contain a verification policy. An inspection form alone is invalid as a Spindle policy.

Any verifier language can implement the [Wasm interface](../../crates/cbcl-witness-wasm/README.md). The standard v3 export is `cbcl_run`. A recursive verifier can opt into `cbcl_run_pinned` to receive its own validated pin. The optional `cbcl_describe` and `cbcl_check` exports work independently. A host returns `Unsupported` for a missing inspection export. CBCL core does not need the interpreter or any knowledge of its operators.

### Verifier function parameters

The [cast guest](../../crates/cbcl-vc/guest/src/lib.rs) implements these functions. The dialect author writes the arguments inside `(verify …)`. The host constructs the context for each invocation.

| Rust guest function | Parameters |
| --- | --- |
| `describe(ctx: &DescribeContext, topic: Option<&str>) -> Result<Description, String>` | The host sets `ctx.name` and `ctx.pin`. A caller can request one topic, for example `Some("verify")`. `None` requests the catalogue of topic and text pairs. |
| `check(ctx: &CheckContext, forms: &[SExpr]) -> Result<(), String>` | The host supplies `ctx.language` (name and pin), `ctx.dialect` (name), `ctx.target` (`None` for cast, `Some(verb)` for acts) and `ctx.fields` (known top-level field constraints). `forms` contains the signed expressions after the pin. |
| `verify(request: Request) -> Verdict` | The host supplies the policy and live inputs together. For these credential packages, `request.policy` contains exactly one `verify` call, the same expression that `check` inspects. |

The [inspection types](../../crates/cbcl-witness-wasm/src/inspection.rs) describe the installed declaration. For a cast, `ctx.fields` is empty. Neither inspector sees the proposed participants. During admission the guest receives an owned [verification request](../../crates/cbcl-witness-wasm/src/abi.rs).

| Request field | Type | Supplied by the host |
| --- | --- | --- |
| `name` | `String` | Selected verifier name. The runner already checked the pin. |
| `policy` | `Vec<SExpr>` | The selected language body from the signed dialect |
| `scope` | `Scope` | `Cast` for a nomination or `Act` for a performative |
| `signer` | `String` | Authenticated key of the envelope signer |
| `simple` | `Message` | Simple act with its witness removed, including recipient, thread and application fields |
| `cast` | `Cast` | Role bindings for this proposal or thread |
| `statement` | `String` | Challenge calculated from the proposal without its proof |
| `evidence` | `SExpr` | The single `:witness` attachment for this target |

A native Rust verifier receives a borrowed `&cbcl_core::witness::Request<'_>`. Its `obligation` contains the language, pin and policy. See the [Wasm interface](../../crates/cbcl-witness-wasm/README.md#verifier-function-parameters) for guest types and exports.

## Other verifiers

### CBCL threads

The [CBCL verifier](../../crates/cbcl-thread/README.md) checks an authenticated
history from another conversation. This treasury requires the mint signer to
appear in the [registry's](../../crates/cbcl-thread/examples/accreditation.cbcl)
`issuers` set. The registry stores agent keys. A string with the same spelling
does not establish membership.

```cbcl
(define treasury (cbcl) @council
  (extend mint (to amount) (tell to :amount amount))
  (shape mint (require :amount integer) (require :registry string))
  (protocol (then begin mint))
  (witness mint
    (lang cbcl :pin "f1220b87489c045aedc4c1fa23c655193dc7ac1ce23b0bb671b66a6c8727ab769088e"
      (verify
        (dialect "f1220c5d2a6adfac9d6e08ffc69ea0d4ba72b2f4746b1de189178bfd06d8c776b6430")
        (root :registry (signed-by @z6MkvDqGT54cXesYGvABpF1UapVNwjCqRcafi4Px6Thv5T3Z))
        (member issuers ?signer)))))
```

There are three different addresses in this example.

| Input | Identifies |
| --- | --- |
| `:pin` | The Wasm implementation and its execution profile |
| `(dialect "…")` | The source rules by canonical dialect hash |
| `:registry` | The chosen source thread by the address of its entire sealed nomination |

The signed mint supplies `:registry "f12206187e861467266ffb564d2c6b7be959c15949f6fa3426de3617421464e0bfcec"`.
The caller chooses a registry and the policy requires that its nomination be
signed by the named key. This key is public test material. Select a trusted
opener in production. To require one specific thread, replace the entire
`root` clause with `(root "f12206187e861467266ffb564d2c6b7be959c15949f6fa3426de3617421464e0bfcec")` and drop the
unused `:registry` shape and field. A fixed selector also works for a cast.

The mint carries the definition and signed envelopes inline in `:witness`.
The verifier installs the source dialect, checks both pins, authenticates the
nomination and every act, and replays ordinary admission with the sealed roles.
Only then does it run the query. Run the example to see the exact attachment.

```sh
cargo run --locked -p cbcl-thread --example registry
```

| Query | Checks |
| --- | --- |
| `(member issuers ?signer)` | Membership in the folded set |
| `(exists (accredit :who ?signer))` | An admitted source act with that typed field |
| `(= (value issued) 1)` | Equality with a folded scalar |

Terms may be agent keys, strings, integers, booleans, the outer authenticated
`?signer` or its proposal challenge `?statement`. Each nested call binds its own
context. For a transaction-specific approval a source can record the challenge
in a signed string field and the caller can ask `(exists (approve :proposal ?statement))`.

**This is a historical claim.** A valid cut may omit later or concurrent acts.
A root pin identifies the conversation. It does not establish the latest state,
current eligibility or the absence of revocations. Do not use an applicant-selected
cut to prove a negative claim about the full registry.

A bad binding, signature, duplicate, rejected act or false query is invalid.
An explicit empty transcript placeholder `:witness ()`, a missing predecessor or
an unavailable required package leaves the check unknown. Supplying different
inline evidence changes the signed act. The verifier performs no network reads.

The package replays up to 32 envelopes per transcript, including the nomination.
Nested `lang cbcl` calls must use the same package pin. Other nested packages
are unavailable in this isolated guest. Ordinary `and` and `or` still apply.
All nested work shares the outer store, fuel and memory limits. The ordinary
attachment and parser limits also apply.

#### Coordinating two conversations

A witness answers a question about the history supplied with an act. It
does not start another conversation, route a request or require anyone to
reply. [Thread-scoped causality](../../specs/SPEC-002-structural-contracts.md#adr-008-thread-scoped-causality)
keeps every `:caused-by` reference inside its own thread.

If requesting, approving and minting are steps in one shared process, express
the sequence in one protocol. If the registry has its own lifecycle, a
participant can take a mint proposal to the registry, obtain a signed approval
for its `?statement`, and attach the relevant history to the mint. The
participant coordinates the exchange. The treasury can independently check
the approval even when the registry is offline.

#### How replay avoids cycles

Each source call checks the full root address against its active ancestors.
If a treasury checks registry A, A checks B and B requests A again, the last
call returns `Invalid` before replay. An independent alternative in an `or`
can still succeed. After a call returns, a sibling can consult the same source.
Two cuts of the same root on one path count as a repeat.

Within each transcript, every cited predecessor must have been admitted
earlier. A missing predecessor leaves the replay pending. The verifier rejects
a closed set of remaining acts that can only justify one another.

Each nested attachment is a proper subtree of the enclosing transcript.
The guest checks that its node count strictly decreases. This allows a new
source to have any local admission index. There is no separate limit on the
number of nested sources. Attachment depth, envelope count and the shared Wasm
budget still limit what fits. The argument relies on inline evidence and
would need revisiting if the verifier could fetch other histories by address.

### Cast credentials

The [peer review dialect](../../crates/cbcl-vc/examples/peer-review.cbcl) checks one author and two reviewers at nomination.

```cbcl
(define peer-review (cbcl) @author
  (roles (author (* reviewer)))
  (extend submit (doc) :from author :to reviewer
    (tell @reviewer doc))
  (extend review (result) :from reviewer :to author
    (tell @author result))
  (protocol (then begin submit review))

  (witness cast
    (lang w3c-researcher-jwt-v1
      :pin "f1220e054d207c007461300b8c8a734416ec5265a13f19c6ec3f79c1844f19f7bece7"
      (verify
        (issuer "did:key:z6MkmNL6xksdEJENGk9Z1qqGsY5njKQdjU1UhnUEUvWyQUVX")
        (at "2026-07-01T00:00:00Z")
        (universities "Sydney" "Melbourne" "ANU")))))
```

The three explicit arguments of `verify` select the trusted issuer, eligibility instant and allowed universities, in that order. `check` requires cast scope and at least three distinct university names.

At admission, the [cast verifier](../../crates/cbcl-vc/guest/src/lib.rs) reads the [implicit parameters](#verifier-function-parameters). `request.signer` identifies the nominator. `request.cast` supplies the author and two reviewers. Each must have a different key and a different allowed institution. The outer `with-roles` carries `:witness` rows of the form `(@key "organisation" "presentation")`. Each participant's wallet signs a presentation bound to `request.statement`. The wallet key can differ from the nominated key. The credential's `cbclKey` must match the nominated key.

Inspect the context and call, check the declaration, then replay signed nominations from the repository root.

```sh
cargo run --locked -p cbcl-vc --example peer_review -- '(lang w3c-researcher-jwt-v1 (describe context))'
cargo run --locked -p cbcl-vc --example peer_review -- '(lang w3c-researcher-jwt-v1 (describe verify))'
cargo run --locked -p cbcl-vc --example peer_review -- '(lang w3c-researcher-jwt-v1 (check))'
cargo test --locked -p cbcl-vc --test peer_review
```

### Spindle

The [treasury](../../crates/cbcl-spindle/examples/treasury.cbcl) contains a local theory and a final query in one block.

```cbcl
  (witness mint
    (lang spindle
      :pin "f1220d3851d4e7b5f6ba383ea86899c780603de311869714880232405d87bcff88c54"
      (verify
        (predicate accredited ((holder symbol)))
        (predicate mandate ((to symbol) (amount integer) (book string)))
        (predicate mint ((holder symbol) (to symbol) (amount integer) (book string)))
        (given (mandate @room 9 "t"))
        (given (trusted @bank))
        (given (attests @bank @alice))
        (given (attests @bank @bob))
        (given (suspended @bob))
        (always recognise
          (and (trusted ?issuer) (attests ?issuer ?holder))
          (accredited ?holder))
        (normally permit
          (and (accredited ?holder) (mandate ?to ?n ?book))
          (may (mint ?holder ?to ?n ?book)))
        (normally freeze
          (and (suspended ?holder) (mandate ?to ?n ?book))
          (forbidden (mint ?holder ?to ?n ?book)))
        (prefer freeze permit)
        (may (mint ?signer ?recipient ?amount ?thread)))))
```

`verify` takes local declarations followed by the literal to prove. The earlier spelling with declarations followed by `(query literal)` is also accepted. Both go through the same parser and evaluator. Rule variables are local. Only variables in the final goal read the request.

Run the [inspection example](../../crates/cbcl-spindle/examples/inspect.rs) from the workspace root. It defaults to the treasury's `mint` target.

```sh
cargo run --locked -p cbcl-spindle --example inspect -- '(lang spindle (describe may))'
cargo run --locked -p cbcl-spindle --example inspect -- '(lang spindle (check))'
```

`describe may` explains permission and its opposing prohibition. `check` validates the policy grammar, predicate arities and sorts, variables, priorities, scope and known top-level field types. For example, declaring `amount` as a string in the query predicate conflicts with the integer shape on `mint`. Unconstrained or optional fields can still be missing or unsuitable at runtime. A successful check promises neither a proof nor sufficient execution budget.

An act signed by `@alice` with `(mint @room :amount 9 :thread t :caused-by begin :witness ())` satisfies the mandate. Changing the recipient, amount or thread removes that support. Bob has the same accreditation, but the suspension rule takes priority.

The [adapter](../../crates/cbcl-spindle/guest/src/bindings.rs) resolves each goal variable once.

| Query variable | Source | Spindle sort |
| --- | --- | --- |
| `?signer` | Authenticated signer of the envelope | `symbol` |
| `?recipient` | Single recipient in the act's address position, here `@room` | `symbol` |
| `?thread` | Thread identifier, here `"t"` whether written as `t` or `"t"` | `string` |
| `?amount` or `?field.amount` | Top-level application field `:amount` | Original atom type, here `integer` |
| `?field.recipient` | Application field `:recipient`, independent of the address | Original atom type |

Use `?name` for an application field `:name`. Use `?field.name` to resolve a name collision. The prefix is stripped once. Routing fields such as `:sender` and `:to`, compiler bookkeeping, `:signer` and `:witness` are never selectable as application fields. A cast check can read only `?signer`.

Predicate parameters accept `symbol`, `integer`, `string`, `bool`, `keyword`, `decimal`, `float` or `any`. The default `any` preserves the tag. For example, `9`, `9m`, `9.0` and `"9"` are distinct. The adapter uses values as data and never parses them as rules. It limits variable-length atoms to 4,096 UTF-8 bytes, grounding to 256 rules and priorities to 2,048 pairs.

A requested input that is missing, repeated, list-valued, oversized or of the wrong sort makes the witness invalid. A query using `?recipient` needs a single address. A recipient list, even one with a single member, cannot fill it. A well-typed query with neither support nor refutation yields `unknown`.

Every participant can recompute the Spindle verdict from the authenticated act, signed dialect and exact verifier package. The act supplies `:witness ()`. The rules use no local clock, network or private state. The pin identifies the package, so peers still need its bytes. A peer missing it can replay once the package arrives. Ordinary admission also depends on having the required causal history.

Run `cargo run --locked -p cbcl-spindle --example mint` to vary each input.

### Computation receipts

```cbcl
  (witness publish-result
    (lang route-certificate-v1
      :pin "f12202b2bdc4b895e2564e351a43a27bc4f07fc96fa90f1c38dc28464c13cc75de934"
      (program shortest-path)))
```

The [route verifier](../../crates/cbcl-parser/examples/proof_carrying_act/guest.rs) reads the signed graph and claimed cost. The proof supplies a challenge, a path and vertex labels. The path attains the cost and the labels establish a matching lower bound.

```sh
cargo run --locked -p cbcl-spindle --example mint
cargo run --locked -p cbcl-parser --example proof_carrying_act
cargo test --locked -p cbcl-vc --test peer_review
```

## Wasm versioning

Distribute the package alongside the dialect. The Wasm pin and the dialect hash both use CBCL's `f1220` SHA-256 multihash encoding. The pin identifies the verifier package and execution profile. The [dialect hash](canonical-encoding.md) covers the canonical dialect, including the expression tree, all pins and every policy argument. In the composed journal the two issuers share a verifier pin. Changing just one issuer changes the dialect hash. A pin cannot reconstruct missing bytes. The [runtime](../../crates/cbcl-witness-wasm/src/runtime.rs) uses a fresh store without imports, a 16 MiB memory ceiling, 4,096 table elements, a 2 MiB encoded request limit and 100,000,000 fuel units per call including allocation. Fuel limits execution under a fixed cost model. It gives no asymptotic complexity or wall-time guarantee.

The standard v3 pin is the CBCL multihash of SHA-256 over the following concatenation.

```text
cbcl-witness-wasm-v3\0wasmi-0.46.0\0postcard-1.1.3\0
fuel as eight big-endian bytes
exact Wasm bytes
```

Each `\0` denotes one zero byte. No line breaks are included. The profile version fixes the [ABI](../../crates/cbcl-witness-wasm/src/abi.rs), instruction restrictions and resource limits. Change the version for incompatible semantics. The signed source contains no separate budget option.

For a package exporting only the `cbcl_run_pinned` verification entry, the runtime inserts `cbcl_run_pinned-v1\0` immediately before the fuel bytes. This distinguishes the opt-in wire format. The [ABI reference](../../crates/cbcl-witness-wasm/README.md#verification) describes both entries.

A target may contain up to 16 calls, including alternatives. Each invoked Wasm call has its own budget. A root can have two targets. The core bounds all witness declarations together to 2,048 nodes and 128 KiB of atoms. Each attachment is limited to 16,384 nodes and 1 MiB of atoms. Both walks have a depth limit of 32. These are additional to ordinary parser limits.

## Machine-checked guarantees

[Lean admission](../../lean-cbcl/LeanCbcl/WitnessGate.lean) and [replay](../../lean-cbcl/LeanCbcl/Witness.lean) establish that ordinary checks remain mandatory, plain admission is unchanged and adding missing immutable packages preserves terminal results. The [quorum proof](../../lean-cbcl/LeanCbcl/WitnessQuorum.lean) projects gated executions to ordinary bounded-counter executions and requires accepted gates for final effects.

The [installed grammar](../../lean-cbcl/LeanCbcl/WitnessInstalled.lean) is deterministic context-free. The [trace results](../../lean-cbcl/LeanCbcl/WitnessTrace.lean) assume fixed local checks on authenticated letters. These claims concern the CBCL framing and protocol language. A guest can perform arbitrary metered computation. The [budget model](../../lean-cbcl/LeanCbcl/WitnessBudget.lean) assumes faithful charging.

The [composition proofs](../../lean-cbcl/LeanCbcl/WitnessComposition.lean) characterise valid and invalid results at any group size. They prove that the short-circuit loop agrees with the full fold and that extending the package store preserves terminal verdicts. The `participant_agreement` theorem proves equal verdicts for the same expression and evidence when the two stores agree on all referenced pins. The [Rust comparison](../../crates/cbcl-parser/tests/witness_composition/mod.rs) runs [686 Lean cases](../../lean-cbcl/WitnessCompositionOracle.lean) through both act and cast admission. The [header comparison](../../crates/cbcl-parser/tests/witness.rs) checks 240 forms against the deterministic grammar. These are finite implementation checks.

Rust tests compare concrete headers, keywords, admission, route certificates, grounding plans and quorum traces against live Lean oracles. The [Spindle binding proofs](../../lean-cbcl/LeanCbcl/SpindleBindings.lean) establish exact types, scope, independence from field order and all-or-nothing binding on decoded inputs. The `participant_agreement` theorem shows that participants who agree on the selected inputs obtain the same verdict under the same policy. The [Spindle bridge](../../lean-cbcl/SpindleBridge.lean) connects successful binding to support in the upstream modal closure, assuming faithful grounding and completed evaluation.

The [typed entry point proofs](../../lean-cbcl/LeanCbcl/WitnessEntries.lean) show that only verification produces an admission result. Given a parsed policy and a conforming act, successful verification implies successful static slot checks. The converse fails. [Rust tests](../../crates/cbcl-spindle/tests/entries.rs) compare [Lean decisions](../../lean-cbcl/WitnessEntriesOracle.lean) for 192 combinations of scope and types and 17 operator lookups. They also exercise a separate Wasm implementation without Spindle.

The [Rust admission tests](../../crates/cbcl-spindle/tests/bindings.rs) compare the pinned Wasm module with a [live Lean model](../../lean-cbcl/SpindleBindingsOracle.lean) on single-fact theories. They distinguish invalid inputs, unsupported queries and proven facts. These comparisons are finite.

The [same-key proofs](../../lean-cbcl/LeanCbcl/SameKey.lean) characterise the exact policy form and successful verification of decoded credentials. They establish subject binding, the half-open eligibility interval, rejection without evidence and composition with ordinary admission. Given a conforming act, valid verification implies a successful static check. [Rust replay tests](../../crates/cbcl-vc/examples/credentialed_review/entries.rs) compare the pinned Wasm package with the [Lean oracle](../../lean-cbcl/SameKeyOracle.lean) on 9 help lookups, 66 static checks and 95 signed review cases.

The [cast proof](../../lean-cbcl/LeanCbcl/CastCredential.lean) shows that a successful nomination covers each cast member exactly once and requires both ordinary admission and a successful policy check. [Rust tests](../../crates/cbcl-vc/tests/peer_review.rs) compare static checks and signed admission with the [Lean oracle](../../lean-cbcl/CastCredentialOracle.lean) across 12 scenarios. The model treats the validity of each decoded presentation as an input.

The [cross-thread proofs](../../lean-cbcl/LeanCbcl/ThreadWitness.lean) show that the root guard accepts exactly paths without a repeated root. The well-foundedness proof orders dependencies first by evidence node count and then by local admission index. A successful call requires a matching root and dialect, the selected authority when configured, authenticated admission and a true query. The model abstracts parsing, signatures, source admission and state folding. Rust compares 3,906 root paths, 144 parent and child size cases and 60 signed replay cases against a [live Lean oracle](../../lean-cbcl/ThreadWitnessOracle.lean). A separate [test](../../crates/cbcl-thread/examples/registry/tests.rs) replays five nested signed sources through the packaged verifier.

The models assume authenticated inputs and faithful key, time and credential decoding. They do not prove the cryptographic libraries, JSON or JOSE processing, help text, serialization, Wasm execution or equivalence of all Rust executions.

```sh
make check
make proof
cargo test --locked -p cbcl-thread-guest --lib -- --include-ignored
cargo test --locked -p cbcl-thread --example registry -- --include-ignored
scripts/build-witness-modules.sh --check
scripts/check-spindle-bridge.sh
cargo test --locked -p cbcl-parser --test witness --test witness_boundary --example proof_carrying_act -- --include-ignored
cargo test --locked -p cbcl-parser --test quorum_runtime witness_quorum -- --include-ignored
cargo test --locked -p cbcl-vc --example credentialed_review --test peer_review -- --include-ignored
cargo test --locked -p cbcl-spindle -- --include-ignored
cargo test --locked -p cbcl-spindle-guest --lib expansion_plan_matches_lean -- --ignored
```
