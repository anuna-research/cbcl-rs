# Evidence of a protocol violation

A verifier checks what participants do in a protocol. For some violations, the verifier must examine more than one signed message.

## Two conflicting messages

A protocol lets Alice send one of two responses to a request: an offer or a refusal. The protocol makes these choices exclusive. Alice signs an offer and sends it to Bob. She signs a refusal for the same request and sends it to Carol.

Bob can check the offer with the evidence he has. Carol can check the refusal with her evidence. Each message can pass its individual check. A verifier that receives the two messages can check the conflict.

| Evidence | Question for the verifier |
|---|---|
| The dialect definition and its address | Does this version make the choices exclusive? |
| The thread and the cited request | Do the two messages apply to the same choice? |
| The two messages and their signatures | Did the same key sign the two choices? |
| The cast at the root of the thread | Which role did that key have? |

The two signed messages give evidence of *equivocation*. In this example, equivocation means that one participant signed the two exclusive choices. A second verifier can check the same evidence. A receiver with only one of the messages cannot identify this conflict.

## An action outside the protocol

Suppose a supplier signs a message that says a parcel arrived. The signature identifies the signer. The protocol can establish that the supplier had the correct role to send the message. Evidence of physical delivery must come from a different source.

The host must apply its own payment policy before it pays the supplier. It must also record which payment it made. The runtime counts only one copy of an act. Payment software must check for a previous payment before it sends money again.

A dialect can require a [[witnesses|witness]] before admitting a delivery claim. The signed policy specifies the evidence and how to check it.

[[authority|Identity, roles and casts]] explains the role check. [[causality|Threads and causality]] explains how a receiver uses incomplete evidence.

Source: Hugo O’Connor, *A Language for Composing Multi-Agent Protocols*, December 1, 2026, sections 4.6, 5.5, and 7.2–7.3.
