# What is CBCL?

The Common Business Communication Language (CBCL) is a protocol language for defining and sharing new protocols. Agents can teach one another these protocols and use them to create distributed stateful objects at runtime. In an open network where participants may act against one another, each can check messages independently, without a central authority or agreement on a global message order.

Friday’s lunch poll is one such object. Alice sends Bob a definition, called a *dialect*, that describes how a poll works. It says how to propose choices, cast a vote, change a ballot, and calculate the tally. Bob’s software already understands CBCL. It can check the definition and decide whether to adopt it, even if it has never encountered this kind of poll before.

Alice opens Friday’s poll with two choices, Sushi and Pizza. Bob votes for Sushi, then changes his vote to Pizza. Each vote identifies the proposal it belongs to. Bob’s revision also identifies the ballot it replaces. If a participant receives the revision first, they can hold it pending until the earlier ballot arrives. Once Alice and Bob have accepted the same messages, both calculate the same tally: one vote for Pizza.

The participants can run different software and may have conflicting interests. Each can authenticate the signer, check a message against the shared rules and the history it cites, and calculate the result independently. Alice can teach Bob how to run the poll without becoming the authority he must trust to count it.

[Read the paper, *A Language for Composing Multi-Agent Protocols*](https://arxiv.org/pdf/2612.00741) · [[quick-start|Run the lunch poll]]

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
