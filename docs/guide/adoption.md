# How a host adopts a dialect

A dialect definition is a CBCL message. One participant can send the definition to another participant during a conversation. Each host decides whether to install it.

## Example of a new dialect

Alice sends Bob a lunch poll definition. Bob already has the core verb `tell`. The definition adds the verbs `propose` and `vote`. Each new verb expands into a core message. The definition also gives the permitted fields and the rules for the tally.

Bob's host first applies its local policy. For example, the policy can require a definition from an approved author. The installer checks the definition. A verb that expands into itself fails the recursion check. The installer also checks expansion limits and the rules for messages, roles, and state.

If installation succeeds, Bob can use the new verbs in the dialect's `lang` scope. Other threads can continue to use their previous definitions. A content address identifies a specific definition. Two hosts that use the same label can compare addresses to check which definition each host uses.

## What the host must decide

An installation check determines whether the definition obeys the language rules. The host decides whether its users can adopt those rules. For example, an application can permit a lunch poll and require separate approval for a payment protocol.

[[dialects|Write a poll dialect]] gives the complete definition. [[messages|Messages and dialects]] shows a message that uses it.

Source: Hugo O’Connor, *A Language for Composing Multi-Agent Protocols*, December 1, 2026, sections 3.1–3.4.
