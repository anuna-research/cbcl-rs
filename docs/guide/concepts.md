# What is CBCL?

Common Business Communication Language (CBCL) lets participants define the rules for a conversation. Each participant can check messages against the same rules.

For example, a buyer sends two purchase requests. A supplier sends the message “I approve.” Which request did the supplier approve? In a CBCL protocol, each approval can have a mandatory reference to its request. It can also specify who can approve a request and how to count the approvals.

## How participants share the rules

A *dialect* is a definition that extends CBCL for a specified use. A participant can send a dialect definition to a second host. The receiving host can accept or refuse installation. Each host can then check messages locally. [[adoption|How a host adopts a dialect]] explains this process.

## The pieces of a conversation

| Concept | In a lunch poll | What it tells the host |
|---|---|---|
| Dialect | The shared definition of a lunch poll | Which verbs, field types, transitions and state rules to install |
| Act | Alice proposes Sushi or Pizza | What a participant actually communicated |
| Thread | Friday’s poll | Which instance of the protocol to evaluate |
| Causal reference | Bob’s vote cites Alice’s proposal | Which earlier act makes the vote possible |
| Authenticated signer | Bob’s verified identity | Whose ballot the vote can change |
| Projection | The tally for Friday | What can be computed from eligible acts in this instance |

A dialect is reusable. The polls for Monday and Friday can use the same definition. Each poll has its own options, participants, and tally.

## Where the runtime fits

A sender gives the runtime an *intent*, such as a request to vote for Pizza. The runtime uses the thread history to make the complete message. The sending host signs the message and sends it.

The receiving host checks the identity of the signer. Its runtime checks the message against the dialect and the available history. If the vote passes admission, the runtime can use it to calculate the tally.

Two receivers can show different tallies while one receiver waits for a message. The receivers can calculate the same tally when they have the same accepted acts, dialect, and evaluation context. The hosts supply message delivery and storage.

## Follow an act through the system

1. [[messages|Messages and dialects]] explains how to read the text on the wire.
2. [[causality|Threads and causality]] follows one vote received out of order.
3. [[authority|Identity, roles and casts]] explains how a thread assigns authority.
4. [[model|The stratified admission pipeline]] shows how a receiver checks Bob’s vote and calculates the tally.
5. [[evidence|Evidence of a protocol violation]] explains how to check two conflicting messages.

Build a receiver in [[js-host|JavaScript]] or [[rust-host|Rust]].

For installation instructions and a complete poll, see [[quick-start|Quick start]].
