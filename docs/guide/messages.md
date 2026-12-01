# Messages and dialects

A CBCL message is an S-expression. Parentheses group a form, the first symbol names its operation, and the remaining values supply its arguments. Here is a complete opener from the lunch poll:

```cbcl
(lang lunch-vote
  (propose @team
    :question "Lunch?"
    :options ("Sushi" "Pizza")
    :caused-by begin
    :thread "friday"
    :from @alice))
```

Read from the outside in. The `lang` wrapper selects the installed dialect. Inside it, `propose` is the verb, also called a performative. `@team` identifies the recipient. A keyword introduces a named field. The question is a string, and the options are a list of two strings. The final fields connect the proposal to a thread and identify the claimed sender.

## How the participants agree on meaning

The receiver needs the definition of `lunch-vote` to interpret `propose`. The definition says how the verb expands into core operations, what shape its fields must have, and where the verb can appear in a conversation. Installation checks the definition before the host uses it. A definition that tries to redefine a core verb, for example, fails at installation even though its parentheses and symbols parse correctly.

A shape can require a list for `:options` and a string for `:choice`. Deciding whether a particular choice appeared in the opener requires information from another act. The dialect expresses that relationship in its state rules. [[dialects|Write a poll dialect]] shows these clauses side by side.

## What has an address?

A message’s wire address identifies structured message content. A later message can cite that address even when two voters sent the same visible word, “Pizza”. The host retains the full canonical message so another receiver can verify what was cited. Use the SDK’s address operation when building a storage index. Hashing the displayed text or a JSON rendering uses different input from CBCL’s canonical encoding.

A dialect can also have a content-derived identity. The JavaScript contract builder exposes a human-readable label alongside the generated dialect name. Distribute the definition and use its verified identity when binding a presentation or exchanging acts. A label such as “poll” alone leaves the reader unable to tell which revision supplied the rules.

Continue with [[causality|Threads and causality]].
