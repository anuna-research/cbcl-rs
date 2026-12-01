# Write a poll dialect

In this example, a participant can propose lunch. Each voter can change a previous vote. A reader needs the original question, the available choices, and the current ballot for each voter. These requirements determine the fields in the dialect.

Save this definition as `lunch-vote.cbcl`. Both host walkthroughs use it.

```cbcl
(define lunch-vote (cbcl) @anuna
  (:state-bounds (max-string 280) (max-list 24))

  (extend propose (to question options)
    (tell to :question question :options options))
  (extend vote (to choice clock)
    (tell to :choice choice :clock clock))

  (shape propose (require :question string) (require :options list))
  (shape vote (require :choice string) (require :clock hlc))

  (protocol (then begin propose) (then propose vote))

  (state
    (question (initial propose :question))
    (options (initial propose :options))
    (domain vote :choice options)
    (ballots (lww-per-signer vote :choice :clock))
    (tally (histogram ballots))))
```

## Decide what a message carries

`extend` gives each verb an expansion into the base language. Both messages deliver information to a recipient using `tell`. In the expansion, `choice` names a parameter and `:choice` names the field carrying its value. The shape requires a string in that field. Quoted `"Sushi"` is a string, while bare `Sushi` is a symbol.

The bounds limit strings and lists carried by state-bearing messages. Try changing `max-list` to 1. The definition still describes a valid dialect. The two-choice opener in the walkthrough now fails when the host checks its shape.

## Decide which messages can follow

`begin` marks the start of a thread. A proposal can open a thread and a vote can cite that proposal. Two participants can vote independently against the same proposal. The host can establish the causal relationship from the cited act’s address even if the messages arrived in reverse order.

## Decide what counts

The first two state fields read the opener. The domain rule uses its options as the permitted choices. The binder refuses a local intent for a choice outside this domain. A received vote can pass admission with a choice outside the domain. The state rules then exclude that vote from the tally.

A raw count of vote messages would count Bob twice if he changed his mind. The ballots map selects a current value for each authenticated signer. The histogram counts values in that map. Define ballots before tally because derived fields refer to earlier fields.

Use this file in [[js-host|a JavaScript host]] or [[rust-host|a Rust host]]. For a different state model, see [[state-rules|Choose a state rule]].

For all definition clauses, see the [[language|CBCL language reference]]. For complete definitions with commentary, see [[examples|Annotated dialects]].
