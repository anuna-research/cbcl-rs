# State language for dialect authors

Use a `(state …)` clause inside a dialect definition to calculate values from accepted acts.
For example, a state field can count approvals or record the value when a chair closes a request.

Start with the approval example below. Use the rule table to find the arguments for each field.
The [grammar](https://github.com/anuna-research/cbcl-rs/blob/main/docs/cbcl-grammar.abnf) gives the syntax.
After parsing, the installer checks names, types, protocols, and lattice rules.
See the [state parser](https://github.com/anuna-research/cbcl-rs/blob/main/crates/cbcl-parser/src/state_parser.rs) for the implementation.

## A complete example

```cbcl
(define approval-count (cbcl) @author
  (:roles (chair (* reviewer)))
  (extend open (to) :from chair :to reviewer (tell to))
  (extend approve (to) :from reviewer :to chair (tell to))
  (extend close (to) :from chair :to reviewer (tell to))
  (protocol (then begin open) (then open (repeat 8 approve close)))
  (state
    (reviewers (context thread roles reviewer))
    (approvals (count approve))
    (threshold enough approvals (count 3))
    (sealed-approvals (count approve))
    (freeze sealed-approvals close supersede)))
```

`approvals` counts distinct accepted acts, not distinct reviewers. Three approvals
can therefore reach `enough` without establishing a quorum of three people.
`reviewers` exposes the sealed role roster as data; the author must define the
policy relating that roster to approvals. `sealed-approvals` reads the count in
`close`'s causal cut. Only an accepted `close` from the declared chair role can
freeze it. Concurrent earliest closes fault instead of electing one by arrival.

Save the example as `approval-count.cbcl` in the repository root. Run this command.

```sh
cargo run -p cbcl-cli -- verify < approval-count.cbcl
```

## Names, arguments, and installation

In the forms below, `name` and `source` are state field names, `verb` is a declared
performative, and `:key` is a message keyword. State field and lattice names match
`[a-z][a-z0-9-]{0,47}`. Strings use quotes, integers are signed 64-bit literals,
and booleans are `#t` and `#f`. Keywords, symbols, and strings are different atom
types: `:target`, `target`, and `"target"` are not interchangeable.
Ordinary data fields also support finite binary64 literals (`1.25`, `1e-3`) with
shape type `float`, and exact decimal literals (`12.34m`) with shape type
`decimal`. The `m` suffix is lowercase; decimal exponents are unsupported.
`integer` and `nonnegative` remain integer-only; `number` accepts all three numeric representations.
Counters and sums require a contract proven integer-only, including named refinements. Decimal JSON values use `{"decimal":"12.34"}` to preserve precision.
See [numeric atoms](https://github.com/anuna-research/cbcl-rs/blob/main/README.md#numeric-atoms) for syntax and normalization.


Each ordinary field is `(name (rule arguments…))`. Field names must be unique.
Derived fields and thresholds reference earlier source fields; an unknown or
forward reference rejects installation. Freeze decorations apply to their source
throughout the clause, including earlier dependencies. Domain declarations apply
to every data rule selecting the named verb. Domain sources must be an opener
list field or a declared thread-role roster, and domain keys must be typed strings.
Unknown heads, wrong arities, invalid paths, and unsupported reads reject; the
installer does not guess an intended meaning.

## State rule keywords

Brackets in this table mean an optional argument, not literal CBCL brackets.
Map arguments are key, value, then clock where applicable.

| Field rule | Observation |
|---|---|
| `(initial open :key)` | Read the sole distinct accepted opener's field. No opener yields absence; competing openers fault, even if their payloads agree. |
| `(exists verb)` | Whether any eligible act of this verb exists. |
| `(count verb)` | Number of distinct eligible act addresses. |
| `(set-union verb :key)` | Distinct contributed values, without removal. |
| `(events verb :key)` | Events retaining their act identity, signer, and selected value. |
| `(values verb :key)` | Distinct surviving values after explicit supersession. Alias: `multi-value-register`. |
| `(values-per-key verb :key :value [delete-verb])` | Surviving values grouped by key, with optional observed deletion. Alias: `multi-value-map`. |
| `(lww-register verb :value :clock)` | Greatest eligible HLC/signer/address candidate. |
| `(lww-per-signer verb :value :clock)` | Greatest surviving candidate separately for each signer. |
| `(lww-map verb :key :value :clock [delete-verb])` | Greatest surviving candidate per key, with optional observed deletion. |
| `(observed-set add-verb remove-verb :key)` | Values from surviving additions; removals cite the additions they observed. |
| `(counter increment-verb decrement-verb :amount)` | Sum increments minus decrements; unrestricted arithmetic, not spending authorization. |
| `(histogram source)` | Count occurrences of values in an earlier supported map source. |
| `(sum source)` | Sum integer values in an earlier supported map source. |
| `(progress verb)` | Greatest established occurrence in the installed finite protocol, rather than the number of acts. |
| `(bounded-counter options…)` | Resource value and account budgets checked against causal evidence. See the resource options below. |
| `(context [path…])` | Read installed dialect, sealed thread, or current observation metadata. |
| `(lift verb (into lattice-name) (contribute rows…) [projection])` | Join declared finite-lattice contributions; optionally project the resulting element. |

The retired heads `last`, `latest-per-signer`, `latest-per-key`, and
`register-per-key` reject. Choose `initial`, a multi-value rule, or an explicit
`lww-*` rule. Trusted-host HLC assumptions and `:replaces` behavior are explained
in [HLC registers](https://github.com/anuna-research/cbcl-rs/blob/main/docs/concepts/hlc-registers.md). Progress installation requires
the selected verb's protocol occurrences to be causally ordered; see
[protocol progress](https://github.com/anuna-research/cbcl-rs/blob/main/docs/concepts/protocol-progress.md).

## Read guarantees and additional entries

Equal accepted sets under the same installed interpretation give equal
observations. This does not make every observation final as history grows.
Ordinary displayed values are snapshots unless their schema identifies a
threshold, frozen read, or immutable context projection. Inspect `state_schema`
for a field's read classification.

### Thresholds

```cbcl
(threshold name source element…)
```

A threshold starts pending, then reaches an alternative, or faults. A successful
answer never changes to another successful answer or returns to pending. Later
inconsistent evidence can make it fault. The source's fault takes precedence.
Alternatives must be nonempty, distinct, correctly typed, and pairwise
incompatible: two different answers cannot both be reached without conflict.

| Element syntax | Eligible source and meaning |
|---|---|
| `#t` | `exists`: at least one eligible act exists. |
| `(count n)` | `count`: at least `n` distinct acts, with `n ≥ 0`. |
| `(member scalar)` | `set-union`, `events`, or a sealed thread-role roster: the scalar is present. |
| `(sum n)` | Numeric `events` whose writer shape requires a `nonnegative` field: sum at least `n`. |
| `(progress n)` | `progress`: established position at least `n`, with `n ≥ 0`. |
| `"element-name"` | A finite `lift`: its carrier has reached that named non-top element or something above it. |
| Integer or `#t` on a finite projection | A checked `stable` projection of uniform integer or boolean type: projected value at least the integer, or true. |

For threshold and finite-lattice forms, `scalar` means string, integer, or
boolean; float and decimal literals are not accepted in these forms.
A bare `fault` is never an alternative.
For an ordinary growing count, `(count 2)` and `(count 3)` cannot be alternatives
in one read: both can hold without conflict. Signed counters, balances, removable
sets, and displayed LWW winners are not generally stable threshold sources.
A sum threshold requires the actual source's nonnegative contributions; it cannot
silently read only the credit half of a signed balance.

Rendered thresholds use `{"status":"pending"}` or
`{"element":…,"status":"reached"}`. Faults use
`{"evidence":[addresses],"reason":…,"status":"fault"}`. Unsupported resource
profiles may have empty evidence; an empty list does not turn a fault into pending.
A finite-lattice fault includes its contributing writers and the applicable
domain initializers or sealed roster roots needed to interpret those writers.
Evidence therefore includes replay context; it is not necessarily a minimal
list of offending messages. An initializer can supply domain membership even
when it is concurrent with the writer.

### Conditions over several sources

```cbcl
(approvals (count approve))
(closed (exists close))
(threshold ready (and (read approvals (count 2)) (read closed #t)))
```

Every `read` names an earlier actual source field and uses that field's existing
threshold element checks. `and` takes at least two children; nesting and repeated
leaves are allowed. Compatible fixed bounds such as `(count 2)` and `(count 3)`
may be conjoined. Repeating a leaf does not add approvals, and independently
growing fields cannot be compared with each other.

The result stays pending until every leaf succeeds, then reaches
`{"status":"reached","element":true}`. Even a standalone condition-form
`(threshold ready (read approvals (count 2)))` returns Boolean true; the direct
form `(threshold ready approvals (count 2))` retains its authored count element.
Faults take precedence over pending siblings, and evidence from every faulting
leaf is unioned and sorted. Each leaf uses its own source's freezer scope;
conditions introduce no shared cut and cannot themselves be freeze targets.
Supersede-frozen sources remain ineligible for stable reads regardless of where
the freeze declaration occurs.

A `read` contributes one condition node; an `and` contributes one plus all child
nodes. The total must fit `max-list`, and element strings/numbers retain the
installed scalar bounds. The schema marks the Boolean threshold with `of: bool`
and a recursive `condition` tree of `read` or `and` nodes. See
[CON-3805](https://github.com/anuna-research/cbcl-rs/blob/main/specs/SPEC-038-lvar-state-kernel.md#con-3805-authored-product-threshold-conditions). Native condition execution is implemented;
the extended Lean model, live oracle coverage and full v0.4 proof acceptance
remain in progress.

### Freezes

```cbcl
(freeze source verb)             ; default policy: supersede
(freeze source verb supersede)
(freeze source verb fault)
```

The verb must have an explicit `:from` role. Before a freezer arrives, the source
is an ordinary observation. The earliest accepted freezer selects the exact
causal cut, including itself. Causally later freezers do not replace it;
concurrent earliest freezers fault with their evidence.

Contributions outside the cut are excluded and recorded under `supersede`, or
produce a terminal fault under `fault`. Freezing does not reject otherwise valid
acts from protocol admission. Frozen output carries `frozen` (the freezer
address), `superseded` (excluded contributors), and `value`. Derived functions
consume the frozen value. Thresholds over factored sources test the current raw
carrier after checking source errors; installation rejects a threshold on a
`supersede`-frozen source. Use separate fields, as in the example, or a `fault`
freeze where appropriate.

A domain-filtered field retains its domain sources as freeze contributions too:
all matching initializer acts and role-roster roots, including malformed or
currently noncontributing evidence. If a source lies outside the cut, `fault`
reports its address together with the freezer; `supersede` records its exclusion.
The freezer must therefore follow the domain evidence as well as its writers to
produce a healthy exact read.

### Domains

```cbcl
(allowed (initial open :targets))
(domain approve :target allowed)
```

Only acts whose `:target` belongs to the declared list contribute to data rules
selecting `approve`. This filters observations, not acceptance. A conflicting
initializer faults dependent observations; it does not silently erase their
history. A domain can instead reference a field declared as
`(context thread roles role-name)`. Progress and resource validators retain the
accepted causal history rather than hiding dependencies with data filters.

## Context paths

All path segments are unquoted symbols. `(context)` returns the complete map;
`(context dialect)`, `(context thread)`, and `(context observation)` return its
three submaps. Supported deeper paths are:

| Prefix | Supported remainder | Meaning |
|---|---|---|
| `dialect` | `name`, `address`, `body-address`, `author` | Installed identity metadata. |
| `dialect` | `roles` or `roles role-name` | Declared roles and their singleton/indexed cardinality. |
| `dialect` | `bounds` or `bounds max-fields`, `bounds max-list`, `bounds max-number`, or `bounds max-string` | Installed state bounds; choose one bound name as a path segment. |
| `thread` | `id`, `root`, `initiator`, `opener` | Sealed thread identity and the accepted opener address when available. |
| `thread` | `roles` or `roles role-name` | Authenticated sealed account rosters. |
| `observation` | `accepted-count`, `frontier` | Current accepted-history size and unreferenced accepted addresses. |

Nested role paths must name a declared role. Missing thread evidence can leave
values absent; malformed casts, conflicting roots, mixed-thread histories, or
conflicting relevant openers fault the affected projections. Fault scope follows
the requested path: reading a role roster does not depend on opener uniqueness.
Dialect projections and supported sealed thread leaf paths are contextual;
whole context/thread maps and observation paths are snapshots. The map contains
no built-in quorum formula, authorization override, clock, or mutable host state.

## Finite lattices and contribution tables

The author supplies finite data tables, not executable merge code:

```cbcl
(lattice phase
  (elements empty ready conflict)
  (bottom empty)
  (top conflict)
  (join
    (empty empty empty) (empty ready ready) (empty conflict conflict)
    (ready empty ready) (ready ready ready) (ready conflict conflict)
    (conflict empty conflict) (conflict ready conflict) (conflict conflict conflict)))
(stage (lift mark (into phase)
  (contribute (:phase "ready" ready))
  (project stable ((empty 0) (ready 1) (conflict 2)))))
(threshold ready-now stage "ready")
```

These entries belong inside `(state …)` and require a declared `mark` with a
shaped `:phase` field. `elements`, `bottom`, `top`, and `join` occur in that order.
Every ordered element pair needs exactly one join row. Installation checks
closure, distinct bottom/top, identity/absorption, associativity, commutativity,
and idempotence. The carrier is limited to 64 elements and the installed
`max-list` bound.

Every matching `contribute` row joins its element; rows are not first-match
branches. A nonmatching act contributes bottom. A `project` table maps every
element exactly once to a string, integer, or boolean; without it the display is
the element's name. `stable` additionally checks an order-preserving projection
into integers or booleans. It enables corresponding scalar thresholds but does
not make every displayed value final. Top always produces a fault.

## Resource options and bounds

`bounded-counter` accepts the following option lists in any order. Unknown or
duplicate options reject installation.

| Option | Meaning |
|---|---|
| `(floor n)` | Required lower bound. |
| `(initial-rights open :allocations)` | Required account allocations from the opener. |
| `(issuers role)` or `(issuers ())` | Required minting role, or disable issuance. |
| `(increment verb :amount)` | Required increment operation. |
| `(decrement verb :amount)` | Required decrement operation. |
| `(transfer verb :recipient :amount)` | Required account-rights transfer. |
| `(ceiling n)` and `(initial-headroom open :space)` | Optional upper bound and matching account headroom; supplied together in account mode. |
| `(transfer-headroom verb :recipient :amount)` | Optional headroom transfer; requires a ceiling. |
| `(ownership account)` | Default account ownership mode. |
| `(ownership collective)` and `(initial open :amount)` | Collective scalar initialization; requires quorum-budget and forbids account allocation/transfer options. |
| `(certification host-gate)` | Default host issuance-gate profile. |
| `(certification quorum-budget (validators key…) (faults f))` | Explicit certificate-runtime profile. |

Collective and quorum-budget profiles need the certificate runtime; plain `fold`
does not establish their finality. See [bounded counters](https://github.com/anuna-research/cbcl-rs/blob/main/docs/concepts/bounded-counter.md),
[example coin](https://github.com/anuna-research/cbcl-rs/blob/main/docs/concepts/example-coin.md), and the
[quorum runtime reference](https://github.com/anuna-research/cbcl-rs/blob/main/docs/reference/quorum-runtime.md) for authority, message fields,
certification, and recovery contracts.

The separate dialect clause `(:state-bounds (max-string n) (max-list n)
(max-number n) (max-fields n))` can tighten the defaults: 2048 for strings,
64 for lists, 10^12 for numbers and 32 for fields. Every bound must be positive
and no greater than its default. Options may be omitted to use defaults;
unknown, duplicate and out-of-range bounds reject.

## Root addresses and migration

A causal root carrying `with-roles` is identified by hashing the canonical
outermost `with-roles` subtree. That includes the sealed role roster and every
wrapper/message inside it. Dialect and transport wrappers outside that selected
subtree do not enter the state identity. Roots without a role wrapper and acts
with predecessors retain the simple-message hash. Root classification uses the
reconstructed predecessor vector: no cause, `begin`, and a typed empty predecessor
vector are roots; this does not extend the accepted wire grammar.

Identical sealed roots have identical addresses. For distinct thread instances,
put a fresh authenticated `:thread` value or nonce inside the selected subtree.
The kernel does not add randomness or read a clock to generate identity.

This changes existing role-root addresses. Reissue each descendant that cites a
changed address, including `:caused-by`, `:replaces`, `:escrow-prev`, and
`:escrow-deps`, then propagate its new address through subsequent acts. Address
sets must be sorted again after substitution. Recompute intent expectations and
revalidate admission and observations; changed hashes can affect address-based
tie-breaking. Authors must authenticate and sign replacement records. Historical
signed records remain immutable; this is an explicit migration to a new history.

The checked-in [migration manifest](https://github.com/anuna-research/cbcl-rs/blob/main/test-vectors/state-role-root-migration.json)
records every old/new address for the affected unsigned conformance fixtures.
The [original snapshot](https://github.com/anuna-research/cbcl-rs/blob/main/test-vectors/state-pre-lvar-bytes.json) retains all
original inputs and literal state bytes. The corpus checks the unaffected
histories unchanged and checks the reissued histories against declared mappings,
original admission verdicts and exact original state bytes. To reproduce only
the approved fixture migration, run
`cargo test -p cbcl-parser --test state_corpus write_role_root_migration -- --ignored --exact`
and review the manifest and three changed vectors before committing.
See [ADR-3807](https://github.com/anuna-research/cbcl-rs/blob/main/specs/SPEC-038-lvar-state-kernel.md#adr-3807-sealed-role-root-identity-migration).

## Contracts and implementation status

[SPEC-019](https://github.com/anuna-research/cbcl-rs/blob/main/specs/SPEC-019-state-rules.md) defines the base state contract;
[SPEC-035 register semantics](https://github.com/anuna-research/cbcl-rs/blob/main/specs/SPEC-035-register-semantics.md) covers HLC registers;
[SPEC-038](https://github.com/anuna-research/cbcl-rs/blob/main/specs/SPEC-038-lvar-state-kernel.md) specifies the Causal Lattice Observation Kernel (CLOK).
SPEC-038 v0.4 remains draft. Native sealed-root identity and its explicit fixture
migration are implemented and under verification;
[authored product reads](https://github.com/anuna-research/cbcl-rs/blob/main/bugs/BUG-012-product-read-composition-has-no-authored-contract.md)
have native implementation under verification; extended condition proofs and
oracle coverage remain pending. The typed authored agreement
proof for the prior single-source inventory is complete, with native extraction and identity premises stated in the
[Lean proof status](https://github.com/anuna-research/cbcl-rs/blob/main/lean-cbcl/README.md#causal-lattice-observation-kernel-clok).

State-bearing messages must use each data keyword once. Repeated data keywords
are rejected during state-shape validation, including repetitions with equal
values, so shape checks and state rules interpret the same value.
