# Threads and causality

A thread groups acts for one conversation. A causal reference gives the receiver evidence that a particular act follows another one. The thread name answers “which poll?” and the cited address answers “which proposal did this voter see?”

## A receiver catches up

Bob sees the proposal on his phone. He sends a vote. A second receiver gets his vote first.

| Arrival | What the receiver knows | Result |
|---|---|---|
| Bob’s vote | It cites a proposal address the receiver lacks | Keep the vote pending |
| Alice’s proposal | It is a valid opener for this poll | Accept the proposal and retry its dependants |
| Retry Bob’s vote | The cited predecessor now satisfies the protocol | Accept the vote |
| Another delivery of Bob’s same vote | Its address is already present | The duplicate adds no ballot |

A pending result means that the receiver needs more evidence. Keep the pending message. If the transport supports retrieval by address, request the missing predecessor. The receiver can check a field type before the predecessor arrives.

## Concurrency and clocks

Bob and Carol can both cite Alice’s proposal. Neither needs to observe the other’s vote. Their acts form two branches, and a receiver can accept either first. A causal frontier describes the currently known ends of those branches. Receiving one later than the other does not make it their causal successor.

Each vote carries a hybrid logical clock (HLC). The receiver uses the causal reference to identify the proposal. The ballot register uses the clock to select between competing writes. It uses the signer and the address to resolve ties. The host saves the previous clock value for each signer. Hosts that share a signer must coordinate clock updates.

Replay the delivery sequence in [[js-host|JavaScript]] or [[rust-host|Rust]]. For how the tally treats two different votes by the same signer, see [[state-rules|Choose a state rule]].
