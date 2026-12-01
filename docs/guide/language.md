# CBCL language reference

CBCL has three layers. The reader converts text into values. The message parser interprets those values as acts. An installed dialect gives additional verbs their meaning.

| If you need to… | Read |
|---|---|
| Write a string, symbol, address, list, integer, float, or decimal | [[syntax|Text and values]] |
| Send a core act, use a custom verb, or exchange a dialect | [[wire|Messages, scope, and wrappers]] |
| Define verbs, substitute arguments, select a template branch, or set expansion limits | [[definitions|Dialect definitions and templates]] |
| Declare field types, defaults, constraints, and named types | [[shapes|Shapes and types]] |
| Specify order, alternatives, joins, repetition, participants, and evidence | [[protocols|Protocols and roles]] |
| Calculate state, define a threshold, freeze a result, or allocate rights | [[state-language|State language]] |

## How to read a form

In the reference tables, names such as `verb`, `role`, and `value` stand for values that you supply. A word in head position, such as `define` or `shape`, selects the operation. Code blocks labeled as complete definitions can go directly into a dialect file.

The [formal grammar](../cbcl-grammar.abnf) gives the productions for tokens, messages, dialects, protocols, shapes, types, and state. Installation also checks relationships between declarations. For example, a shape must refer to a verb that the dialect defines or inherits.

## How to check an input

| Input | Check | What the result tells you |
|---|---|---|
| Any CBCL value | `cbcl-cli parse --sexpr` | The reader can consume the complete expression. |
| A message | `cbcl-cli parse` | The message passes the CLI parsing and validation pipeline. |
| A dialect file | `cbcl-cli verify < file.cbcl` | The CLI reports the checks that it performed. |
| A dialect for use by an application | Install it in the [[rust|Rust registry]] or with the [[javascript|JavaScript SDK]]. | The host has a definition for subsequent operations. |
| An act in a thread | Check admission against the authenticated history. | The result is accepted, pending, or rejected. |

For a complete trace through a receiver, see [[js-host|JavaScript]] or [[rust-host|Rust]]. To study an existing definition, see [[examples|Annotated dialects]].
