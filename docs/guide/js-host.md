# Receive and replay a thread in JavaScript

This receiver gets a vote before it gets the proposal. It also gets a second copy of the vote. The example shows the verdict and the tally at each stage.

1. Install `@anuna/cbcl`.
2. Save the definition from [[dialects|Write a poll dialect]] as `lunch-vote.cbcl`.
3. Create `receive.mjs` in the same directory.
4. Add the code blocks to the file in the sequence shown.

## Open the poll

```js
import { readFile } from 'node:fs/promises';
import { actRecord, createRuntime, makeHlc, openerText, ThreadStore } from '@anuna/cbcl/object';

const source = await readFile(new URL('./lunch-vote.cbcl', import.meta.url), 'utf8');
const runtime = createRuntime(source);
const thread = 'friday';
const open = actRecord(openerText({
  dialect: runtime.info.name, verb: 'propose', room: '@team', thread, from: '@alice',
  fields: { question: 'Lunch?', options: ['Sushi', 'Pizza'] },
}), '@alice');
```

The example supplies a test identity to `actRecord`. In a network application, authenticate the signer before you call this function. A sender can put another name in the `:from` field.

## Bind a vote on the sender

```js
const clock = makeHlc({ nowMs: 1 });
const intent = runtime.intend(thread, [open], '@bob', 'vote', { choice: 'Sushi', clock });
if (!intent.ok) throw new Error(intent.reason);
const vote = actRecord(intent.canonical, '@bob');
```

Bob has seen Alice’s opener. The binder uses that history to supply the causal reference and produces canonical act text. The fixed clock makes this run reproducible. A live host issues a clock per signer and retains its previous stamp across restarts.

## Deliver in reverse order

```js
const inbox = new ThreadStore();
inbox.append(vote);
console.log(runtime.verdicts(thread, inbox.messages(thread)).get(vote.cid));

inbox.append(open);
console.log(runtime.verdicts(thread, inbox.messages(thread)).get(vote.cid));
console.log(inbox.append(vote));
console.log(JSON.stringify(runtime.read(thread, inbox.messages(thread)).tally));
```

Run `node receive.mjs`. The inbox stores received records. The runtime retries pending records as the accepted set grows, then folds the accepted records.

```text
pending
accepted
false
{"Sushi":1}
```

`false` is the store’s response to inserting the same address twice. A vote at a new address is a different act. Whether it changes the tally depends on which signer cast it.

## Change Bob’s ballot

Append this block to the script. Run the script again. The binder can now identify the previous vote that Bob wants to replace.

```js
const edit = runtime.intend(thread, inbox.messages(thread), '@bob', 'vote', {
  choice: 'Pizza', clock: makeHlc({ previous: clock, nowMs: 2 }),
});
if (!edit.ok) throw new Error(edit.reason);
const revised = actRecord(edit.canonical, '@bob');
inbox.append(revised);
console.log(JSON.stringify(runtime.read(thread, inbox.messages(thread)).tally));
```

The last line is `{"Pizza":1}`. Both vote records remain available for replay. The projected ballot for Bob has changed. See [[diagnostics|Diagnose a missing vote]] for how to trace each stage independently.
