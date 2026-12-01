# Identity, roles and casts

A message can name Alice in its sender field. The receiver still needs evidence that Alice sent it. The host authenticates the signer. It supplies the signer identity and the canonical message to the runtime. The runtime uses the signer identity to check authority. In a poll, this identity selects the ballot that a vote can change.

## One protocol, different people in each thread

An approval dialect might name two roles, chair and reviewer. Its definition can say that the chair opens a request, reviewers approve it and the chair closes it. Those roles are part of the reusable definition. The *cast* assigns actual participant keys to roles for a particular thread.

The opener carries the cast in a `with-roles` wrapper. Later acts ultimately cite that root, tying the role assignment to the conversation. A chair for one request can be a reviewer on another. Supply the root and its causal history when checking later acts. A receiver missing the root may have to wait before judging a role-scoped message.

## Participation and counting

The opener names the keys for each role. A nominee participates when that person signs an act for the role. Some steps require an act from every reviewer. If one reviewer never replies, the step can remain incomplete. The opener fixes the membership of an indexed role.

Decide separately what the projection counts. Three approval acts can come from one reviewer. A requirement for three distinct reviewers needs a signer-aware rule and the appropriate role check. A count of distinct message addresses alone answers how many approvals arrived.

See [[state-rules|Choose a state rule]] for counting and [[diagnostics|Diagnose a missing vote]] for the evidence to inspect on receipt.
