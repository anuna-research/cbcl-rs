# Diagnose a missing vote

Identify the first stage that gives an unexpected result. Save the dialect definition and the thread identifier. Save the complete message with the authenticated signer identity. Record the addresses of its predecessors. Use these inputs to repeat the check.

| Symptom | Examine | What to do |
|---|---|---|
| The application cannot install the dialect | Parse error, undefined verb, redefined core verb or invalid state reference | Check the definition on its own. Declare source state fields before the fields derived from them. |
| The Vote button gives no act | The sender’s intent result and local opener | Check the choice against the options. Supply a valid clock. A refused intent has no canonical vote to deliver. |
| A delivered vote is pending | Its cited predecessor and the receiver’s accepted history | Get the missing predecessor. Check its admission. If the runtime accepts it, retry the vote. |
| Admission rejects the act | The returned reason, field types, bounds and authenticated signer | Compare the actual message to the installed definition. For role-scoped verbs, examine the root’s cast. |
| Admission succeeds but the tally does not change | Domain eligibility, address, signer and competing ballots | Check for duplicate delivery. Check the domain. Examine the current ballot for this signer. |

## Reproduce each stage

Use [[cli|the command line]] to isolate parsing or examine a definition. In a JavaScript receiver, `runtime.admit(thread, history, candidate)` returns the individual verdict. `runtime.verdicts(thread, records)` shows which records are pending, accepted or rejected after replay. `runtime.read(thread, records)` exposes the projections. Examine the per-signer ballots map before its histogram.

In Rust, check the outer `Result` of `admit_str` before you decode its JSON verdict. A frame error prevents evaluation. In this poll, a pending vote is waiting for the proposal. Supply only accepted records to the native fold, as in [[rust-host|Admit and fold a thread in Rust]].

## Diagnose a pending witness

If the dialect requires a [[witnesses|witness]], a vote can stay pending even after the proposal arrives. Check whether the host has each required package by pin. A valid alternative settles `or`, while `and` still needs every child to pass. A verifier can also return `Unknown` when its evidence is inconclusive. A missing required `:witness` field is invalid. The sender must sign a corrected act.

## Check a verifier policy

Use [[rust-host|the Rust host]] to inspect the target declared by the dialect. For Spindle, `(lang spindle (describe may))` explains the permission operator. `(lang spindle (check))` checks the target's policy before you have a live message.

| Result | Next step |
| --- | --- |
| `PinMismatch` | Load the exact verifier from the signed declaration. |
| `Unsupported` | The package lacks that inspection entry point. It can still verify acts. |
| `Diagnostic` | Read the package's explanation. For example, check that `?amount` has the sort required by its predicate. |
| `(ok)` followed by a rejected act | Inspect the signed inputs and actual proof. Static checking leaves missing fields, value checks, inference and fuel for verification. |

For the journal, `(lang w3c-researcher-same-key-v1 (describe signer))` explains how the subject maps to the act key. If `(check)` succeeds and the review still fails, check the credential signature, accreditation, organisation and eligibility at the signed instant. A wrong act signature fails before the credential verifier runs.

## Check a refused vote

Run the [[poll|lunch poll example]]. Bob first votes for Sushi. The receiver accepts that vote. Bob then tries to vote for Soup. The sender refuses that choice because the proposal lists only Sushi and Pizza. The receiver gets no second vote. The example prints:

```text
Soup rejected: outside the proposed options
Tally: {"Sushi":1}
```

## Check a rejected proposal

Copy the poll dialect as shown in [[poll|Run a lunch poll]]. In your copy, change `(max-list 24)` to `(max-list 1)`. Run the example with that file.

```sh
node node_modules/@anuna/cbcl/examples/lunch-vote.mjs poll.cbcl
```

The receiver rejects the proposal because it contains two options. Look for this error:

```text
Error: {"verdict":"rejected","reason":"state shape: shape violation: :options of 'propose' exceeds max-list 1"}
```

The program stops before Bob can vote or the receiver can print a tally.
