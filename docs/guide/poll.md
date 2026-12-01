# Count a vote

Run a complete thread locally with the example bundled in the JavaScript SDK. From a Node project with `@anuna/cbcl` installed, run:

```sh
node node_modules/@anuna/cbcl/examples/lunch-vote.mjs
```

```text
Verified lunch-vote
Soup rejected: outside the proposed options
Tally: {"Sushi":1}
```

## Follow the accepted vote

Alice opens a thread with Sushi and Pizza as the options. Bob supplies a choice and a clock. The runtime binds his intent to the thread and returns canonical act text. The example pairs that text with Bob’s local fixture identity, checks admission, and appends the accepted record. Reading the thread folds those records into the tally.

## Change the rule

Copy the shipped dialect into your project:

```sh
cp node_modules/@anuna/cbcl/dist/lunch-vote.cbcl poll.cbcl
node node_modules/@anuna/cbcl/examples/lunch-vote.mjs poll.cbcl
```

Find `(domain vote :choice options)`. This rule limits a ballot to the opener’s options, so the attempt to vote for Soup fails while binding the intent. To see a different failure, change `(max-list 24)` to `(max-list 1)` and rerun. The two-option opener now exceeds the shape bound before Bob can vote.

For the responsibilities of a networked host, see [[model|How a thread becomes state]].
