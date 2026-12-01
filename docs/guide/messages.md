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

The receiver needs the definition of `lunch-vote` to interpret `propose`. The definition gives the expansion of the verb and the types of its fields. The protocol specifies where the verb can occur. The installer checks the definition. For example, it rejects a definition that changes a core verb.

A shape can require a list for `:options` and a string for `:choice`. Deciding whether a particular choice appeared in the opener requires information from another act. The dialect expresses that relationship in its state rules. [[dialects|Write a poll dialect]] shows these clauses side by side.

## What has an address?

A message’s wire address identifies structured message content. A later message can cite that address even when two voters sent the same visible word, “Pizza”. The host retains the full canonical message so another receiver can verify what was cited. Use the SDK’s address operation when building a storage index. Hashing the displayed text or a JSON rendering uses different input from CBCL’s canonical encoding.

A dialect can also have a content address. The JavaScript contract builder supplies a label and a generated dialect name. The label helps people find the definition. The content address identifies its version. See [[adoption|How a host adopts a dialect]].

Continue with [[causality|Threads and causality]].
