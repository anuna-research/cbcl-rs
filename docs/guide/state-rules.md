# Choose a state rule

Start with the question a reader will ask. Suppose Alice proposes lunch, Bob votes Sushi, Carol votes Sushi and Bob changes to Pizza. There are three vote acts, two voters and one current vote for each option. A useful field name should tell the reader which of those numbers it contains.

| Reader’s question | Rule or combination | Result for this history |
|---|---|---|
| What did Alice ask? | `initial` on the proposal’s question | The opener’s question |
| Has anyone voted? | `exists` on vote | True |
| How many eligible vote acts occurred? | `count` on vote | Three |
| Which choices appeared? | `set-union` over the choice field | Sushi and Pizza |
| What is each voter’s current choice? | `lww-per-signer` on choice and clock | Bob → Pizza, Carol → Sushi |
| How many voters currently favour each option? | `histogram` of those ballots | One for each option |

## Keep the input you will need later

A tally alone cannot tell which voter changed their mind. Record the authenticated act history and derive the current map before aggregating it. When a client reconnects, merging an already-seen address contributes no additional act. A genuinely new vote by the same signer can move one count from Sushi to Pizza.

## Choose a conflict policy

Use a last-writer-wins register when the product wants a single selected value and accepts the dialect’s ordering rules. Use a multi-value register when the reader should see competing edits until a later act supersedes them. For a collection with removals, an observed set lets a removal cite the additions it saw. A concurrent addition can survive because the remover never observed it.

The [[dialects|poll definition]] makes another policy explicit. Its domain limits every vote contribution to a choice offered in the opener. The same act can be correctly shaped and causally admissible yet contribute to none of the vote-derived fields.

## Decide when a read is final

Two replicas with equal accepted sets under the same interpretation can agree on a value that will change tomorrow. An `exists` field can become true when a qualifying act arrives. A tally can rise or fall as voters revise ballots. If the application needs a result tied to a closing act, design a protocol step for closure and consult the freeze rule’s handling of the closing act’s causal past and competing closes.

For rule signatures, thresholds, freezes and bounded resources, consult the [state language reference](https://github.com/anuna-research/cbcl-rs/blob/main/docs/reference/state-language.md).
