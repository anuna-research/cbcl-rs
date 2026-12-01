# How a thread becomes state

A lunch poll has three different questions to answer. Is the poll definition valid? Does this vote belong in this thread? What is the tally after all accepted votes?

For an introduction to the terms used here, start with [[concepts|What is CBCL?]].

## Install the rules

The dialect defines verbs, field shapes, causal relationships and state rules. Install it once and retain its verified definition. The lunch poll’s opener supplies a list of options. Its vote verb carries a choice and a clock.

## Admit an act

An intent describes what a participant wants to do. The runtime uses the thread history to bind that intent to canonical message text. A receiving host authenticates the signer and checks the act against the dialect and its causal predecessors before adding it to the accepted history. A sender may produce valid-looking text for a choice that the opener never offered.

## Read the projection

The poll selects the current ballot per signer and builds a histogram of those ballots. A participant can change their vote without gaining a second place in the count. Persist the accepted acts and their authenticated signer identities so the host can reconstruct the projection. A host issuing clocked acts also persists the signer’s clock across restarts.

Run [[poll|Count a vote]] to see the accepted history produce a tally.

## Protocol reference

Use the [state language reference](https://github.com/anuna-research/cbcl-rs/blob/main/docs/reference/state-language.md) to choose state rules and check their arguments. The [canonical encoding reference](https://github.com/anuna-research/cbcl-rs/blob/main/docs/reference/canonical-encoding.md) explains how hosts derive addresses for acts and dialects.
