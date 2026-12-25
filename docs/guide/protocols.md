# Protocols and roles

A protocol describes the predecessors that permit each verb. The receiver checks the addresses in the message against acts in the same thread.

| Step | Meaning |
|---|---|
| `(then begin open)` | Permit an opening step. |
| `(then open review close)` | Add two edges. A review follows an open. A close follows a review. |
| `(then (any accept refuse) record)` | A record can follow either named predecessor. |
| `(then (all inspect approve) release)` | The receiver must have evidence from the two predecessors before release. |
| `(then begin (repeat 3 tick))` | Permit three positions for the verb along a causal chain. |

A protocol can contain one or more `then` clauses. Each clause has two or more steps. An `any` or `all` group has two or more members.

A repeat has a positive integer count and a nonempty body. It can contain nested repeats. The parser expands a repeat within a finite budget. The wire message uses the original verb name at each position.

## Use `any` to record a decision

A reviewer can accept or refuse a request. Either response permits a record.

```cbcl
(define request-review (cbcl) @team
  (extend open (to) (tell to))
  (extend accept (to) (tell to))
  (extend refuse (to) (tell to))
  (extend record (to) (tell to))
  (protocol
    (then begin open (any accept refuse))
    (then (any accept refuse) record)))
```

For example, Alice opens a request. Bob refuses it. Alice can record the decision with Bob’s refusal as its predecessor. She does not need an acceptance. The opening act alone does not permit a record.

## Use `all` to release a shipment

A shipment needs two checks. One checks the label. The other checks the seal.

```cbcl
(define shipment-check (cbcl) @team
  (extend open (to) (tell to))
  (extend check-label (to) (tell to))
  (extend check-seal (to) (tell to))
  (extend release (to) (tell to))
  (protocol
    (then begin open)
    (then open check-label)
    (then open check-seal)
    (then (all check-label check-seal) release)))
```

Both checks can follow the same opening act. They can occur in either order. The release must cite both checks. If the receiver gets the release before it gets the cited seal check, it must wait for that evidence.

### Run the shipment trace

Use Node.js 22.6 or later. In a new directory, install the SDK.

```sh
npm init -y
npm install --save-exact @anuna/cbcl@0.3.1
```

Save the complete shipment definition above as `shipment-check.cbcl`. Save this program beside it as `shipment-trace.mjs`.

```js
import { readFile } from 'node:fs/promises';
import { actRecord, createRuntime } from '@anuna/cbcl/object';

const dialect = await readFile(new URL('./shipment-check.cbcl', import.meta.url), 'utf8');
const runtime = createRuntime(dialect);
const thread = 'shipment-17';

// These acts use a fixed test identity. All verbs and addresses come from this fixture.
function act(verb, cause) {
  const text = `(lang shipment-check (${verb} @team :caused-by ${cause}
    :thread "shipment-17" :from @alice))`;
  return actRecord(text, '@alice');
}

const open = act('open', 'begin');
const label = act('check-label', open.cid);
const seal = act('check-seal', open.cid);
const both = [label.cid, seal.cid].sort().join(' ');
const release = act('release', `(${both})`);
const incomplete = act('release', label.cid);

function verdict(history, candidate) {
  return runtime.admit(thread, history, candidate).verdict;
}

console.log('Seal in transit:', verdict([open, label], release));
console.log('Seal delivered:', verdict([open, label, seal], release));
console.log('Only label cited:', verdict([open, label, seal], incomplete));
```

Run the program.

```sh
node shipment-trace.mjs
```

Expected output

```text
Seal in transit: pending
Seal delivered: accepted
Only label cited: rejected
```

The first two calls check the same release. Its seal reference is present in both calls. The second call supplies the missing act. The last call checks a different release. Both checks are available, but the release cites only the label check.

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

### Require evidence for a cast

To require exactly two reviewers, add this clause to the review definition above.

```cbcl
(witness cast (= (count (role reviewer)) 2))
```

The opener pins the dialect and supplies `:witness ()` on `with-roles`. The reference verifier counts the reviewer keys in the cast. Bob and Carol meet the rule. Bob alone fails it. The receiver still checks who signs each review and which request it follows. See [[witnesses|Witnesses]] for rules on individual acts.

## Local evidence

The default locality mode is `(:causal-locality reject)`. The installer checks the evidence routes for each endpoint. With `(:causal-locality derive)`, the installer can derive routes for more header evidence. The header can identify a predecessor without its payload. Some completion checks use only full acts.

A missing predecessor can leave an act pending. A known predecessor of the wrong type can cause rejection. An accepted act can affect the fields in [[state-language|the state clause]]. See [[examples|Annotated dialects]] for repeat positions and role-scoped edits.
