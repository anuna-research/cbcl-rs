# What is CBCL?

Common Business Communication Language (CBCL) lets participants agree on what a message *does*. Consider a purchase request. “I approve” in a chat room leaves a reader to work out which request, which approver, and whether a second approval replaces the first. A CBCL dialect can give the approval a verb, require it to cite a particular request, restrict who may send it, and define how to count it. Each participant can then compute the status from the messages they have accepted.

## The pieces of a conversation

| Concept | In a lunch poll | What it tells the host |
|---|---|---|
| Dialect | The shared definition of a lunch poll | Which verbs, field types, transitions and state rules to install |
| Act | Alice proposes Sushi or Pizza | What a participant actually communicated |
| Thread | Friday’s poll | Which instance of the protocol to evaluate |
| Causal reference | Bob’s vote cites Alice’s proposal | Which earlier act makes the vote possible |
| Authenticated signer | Bob’s verified identity | Whose ballot the vote can change |
| Projection | The tally for Friday | What can be computed from eligible acts in this instance |

A dialect is reusable. Monday’s poll and Friday’s poll can use the same definition and have entirely different options, participants and tallies.

## Where the runtime fits

On the sending side, an application expresses an intent such as “vote Pizza”. The runtime can bind the intent against a particular thread and produce the complete message. The host signs and delivers it. On the receiving side, a host authenticates the signer and passes the message to the runtime. Each receiver can check the causal reference, admit the act, and read the resulting state locally.

That division matters when two people are offline. Alice can know about a proposal while Bob’s receiver still lacks it. Their screens can legitimately differ. Once both hosts have the same accepted acts, dialect and evaluation context, they can derive the same tally. Delivery, storage, identity verification and retry scheduling belong to the surrounding application.

## Follow an act through the system

1. [[messages|Messages and dialects]] explains how to read the text on the wire.
2. [[causality|Threads and causality]] follows one vote received out of order.
3. [[authority|Identity, roles and casts]] explains how a thread assigns authority.
4. [[model|Admission and derived state]] follows an accepted vote into the tally.

To see the pieces running together, build the receiver in [[js-host|JavaScript]] or [[rust-host|Rust]].
