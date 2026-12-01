# Diagnose a missing vote

Identify the first stage that gives an unexpected result. Save the dialect definition and the thread identifier. Save the complete message with the authenticated signer identity. Record the addresses of its predecessors. Use these inputs to repeat the check.

| Symptom | Inspect | What to do |
|---|---|---|
| The application cannot install the dialect | Parse error, undefined verb, redefined core verb or invalid state reference | Check the definition on its own. Declare source state fields before the fields derived from them. |
| Clicking Vote produces no act | The sender’s intent result and local opener | Check the choice against the opener’s options and supply a valid clock. A refused intent has no canonical vote to deliver. |
| A delivered vote is pending | Its cited predecessor and the receiver’s accepted history | Fetch or await the missing predecessor, admit it, then retry the original candidate. |
| Admission rejects the act | The returned reason, field types, bounds and authenticated signer | Compare the actual message to the installed definition. For role-scoped verbs, inspect the root’s cast. |
| Admission succeeds but the tally does not change | Domain eligibility, address, signer and competing ballots | Check for redelivery, an out-of-domain choice, or a later winning ballot from the same signer. |

## Reproduce each stage

Use [[cli|the command line]] to isolate parsing or inspect a definition. In a JavaScript receiver, `runtime.admit(thread, history, candidate)` returns the individual verdict. `runtime.verdicts(thread, records)` shows which records are pending, accepted or rejected after replay. `runtime.read(thread, records)` exposes the projections. Inspect the per-signer ballots map before its histogram.

In Rust, check the outer `Result` of `admit_str` before decoding its JSON verdict. A frame error prevents evaluation. A pending verdict means evaluation succeeded with incomplete causal evidence. Feed only accepted records to the native fold, as in [[rust-host|Admit and fold a thread in Rust]].

## Two failures that look identical in the UI

Run the [[poll|lunch poll example]] with Sushi and Pizza as the options. Try a vote for Soup. The binder refuses the intent. The receiver gets no vote.

Change the maximum list length to one. Run the example again. The receiver now rejects the two-option opener. In both cases the tally has no votes. The intent result and the opener verdict identify the cause.
