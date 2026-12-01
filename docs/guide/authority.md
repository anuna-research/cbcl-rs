# Identity, roles and casts

A message can name Alice in its sender field. The receiver still needs evidence that Alice sent it. Authentication takes place in the host, which supplies the authenticated signer alongside the canonical message. The runtime uses that identity when checking authority and computing signer-specific state. In the lunch poll, assigning Bob’s vote to Carol would change whose ballot gets updated.

## One protocol, different people in each thread

An approval dialect might name two roles, chair and reviewer. Its definition can say that the chair opens a request, reviewers approve it and the chair closes it. Those roles are part of the reusable definition. The *cast* assigns actual participant keys to roles for a particular thread.

The opener carries the cast in a `with-roles` wrapper. Later acts ultimately cite that root, tying the role assignment to the conversation. A chair for one request can be a reviewer on another. Supply the root and its causal history when checking later acts. A receiver missing the root may have to wait before judging a role-scoped message.

## Participation and counting

Naming someone in the cast nominates them. A nominee participates by signing an act attributable to the role. A silent participant can leave a protocol waiting when a step requires every reviewer. The roster of an indexed role is fixed at open, so “every reviewer” has a definite set of keys.

Decide separately what the projection counts. Three approval acts can come from one reviewer. A requirement for three distinct reviewers needs a signer-aware rule and the appropriate role check. A count of distinct message addresses alone answers how many approvals arrived.

See [[state-rules|Choose a state rule]] for counting and [[diagnostics|Diagnose a missing vote]] for the evidence to inspect on receipt.
