# Protocols and roles

A protocol describes the predecessors that permit each verb. The receiver checks the addresses in the message against acts in the same thread.

| Step | Meaning |
|---|---|
| `(then begin open)` | Permit an opening step. |
| `(then open review close)` | Add two edges. A review follows an open. A close follows a review. |
| `(then (any accept refuse) record)` | A record can follow either named predecessor. |
| `(then (all inspect approve) release)` | A release requires evidence of both predecessors. |
| `(then begin (repeat 3 tick))` | Permit three positions for the verb along a causal chain. |

A protocol can contain several `then` clauses. Each clause has at least two steps. An `any` or `all` group has at least two members. A repeat has a positive integer count and a nonempty body. It can contain nested repeats. The parser expands a repeat within a finite budget. The wire message uses the original verb name at every position.

## Roles and recipients

```cbcl
(define review-request (cbcl) @team
  (:roles (chair (* reviewer)))
  (extend open (to) :from chair :to (chair reviewer) (tell to))
  (extend review (to) :from reviewer :to chair (tell to))
  (protocol (then begin open review)))
```

The role `chair` has one key. The indexed role `(* reviewer)` has one or more keys. The sender annotation names one role. The recipient annotation names a role or a list of roles. The thread root binds those roles to keys with `with-roles`. For example, the cast could contain `((chair @alice) (reviewer @bob @carol))`.

The receiver checks the authenticated signer against the cast. For an indexed-role join, it also checks the required participants. Two messages from one participant cannot establish participation by two distinct keys.

## Local evidence

The default locality mode is `(:causal-locality reject)`. The installer checks whether each endpoint can see the evidence for its step. With `(:causal-locality derive)`, the installer can derive routes for additional header evidence. The header can identify a predecessor without disclosing its payload. Some completion checks require full acts.

A missing predecessor can leave an act pending. A known predecessor of the wrong type can cause rejection. An accepted act can affect the fields in [[state-language|the state clause]]. See [[examples|Annotated dialects]] for repeat positions and role-scoped edits.
