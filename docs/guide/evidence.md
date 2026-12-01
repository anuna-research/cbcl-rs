# Evidence of a protocol violation

A verifier checks what participants do in a protocol. For some violations, the verifier needs more than one signed message.

## Two conflicting messages

A protocol permits Alice to send an offer or a refusal for one request. The protocol makes these choices exclusive. Alice signs an offer and sends it to Bob. She signs a refusal for the same request and sends it to Carol.

Bob can check the offer with the evidence he has. Carol can check the refusal with her evidence. Each message can pass its individual check. A verifier that receives both messages can check the conflict.

| Evidence | Question for the verifier |
|---|---|
| The dialect definition and its address | Does this version make the choices exclusive? |
| The thread and the cited request | Do both messages apply to the same choice? |
| Both messages and their signatures | Did the same key sign both choices? |
| The cast at the root of the thread | Which role did that key have? |

The two signed messages give evidence of *equivocation*. In this example, equivocation means that one participant signed both exclusive choices. Another verifier can check the same evidence. A receiver that has only one message still needs the other message to identify this conflict.

## An action outside the protocol

Suppose a supplier signs a message that says a parcel arrived. The signature identifies the signer. The protocol can establish that the supplier had the correct role to send the message. Evidence of physical delivery must come from another source.

A host that pays the supplier needs its own payment policy. It must also record which payment it made. The runtime counts a duplicate act once. Payment software must check for a previous payment before it sends money again.

[[authority|Identity, roles and casts]] explains the role check. [[causality|Threads and causality]] explains how a receiver uses incomplete evidence.

Source: Hugo O’Connor, *A Language for Composing Multi-Agent Protocols*, December 1, 2026, sections 4.6, 5.5, and 7.2–7.3.
