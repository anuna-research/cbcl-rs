# Threads and causality

A thread groups acts for one conversation. A causal reference gives the receiver evidence that a particular act follows another one. The thread name answers “which poll?” and the cited address answers “which proposal did this voter see?”

## A receiver catches up

Imagine Bob votes on his phone after seeing Alice’s proposal. A second receiver gets Bob’s message first.

| Arrival | What the receiver knows | Result |
|---|---|---|
| Bob’s vote | It cites a proposal address the receiver lacks | Keep the vote pending |
| Alice’s proposal | It is a valid opener for this poll | Accept the proposal and retry its dependants |
| Retry Bob’s vote | The cited predecessor now satisfies the protocol | Accept the vote |
| Another delivery of Bob’s same vote | Its address is already present | The duplicate adds no ballot |

A pending result exposes a gap in this receiver’s evidence. Keep the message and retrieve the cited predecessor if your transport supports fetching by address. A shape violation, such as an integer where a string is required, is already decidable from the message itself.

## Concurrency and clocks

Bob and Carol can both cite Alice’s proposal. Neither needs to observe the other’s vote. Their acts form two branches, and a receiver can accept either first. A causal frontier describes the currently known ends of those branches. Receiving one later than the other does not make it their causal successor.

The poll also carries a hybrid logical clock (HLC) for its ballot register. Causal references and clocks serve different reads. The receiver follows a reference to check which proposal permitted an act. The register uses the clock, signer and address ordering to select among competing writes. A host issuing timestamps tracks its previous stamp per signer, including across restart. Two hosts sharing one signer need coordinated issuance.

Replay the delivery sequence in [[js-host|JavaScript]] or [[rust-host|Rust]]. For how the tally treats two different votes by the same signer, see [[state-rules|Choose a state rule]].
