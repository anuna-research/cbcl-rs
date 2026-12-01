# Messages, scope, and wrappers

A message is a nonempty list with a symbol in the first position. That symbol selects a core verb, a wrapper, a meta operation through `meta`, or a dialect through `lang`.

## Core verbs and arguments

| Verbs | Conventional use |
|---|---|
| `tell`, `ask`, `reply` | Send information, request information, or answer a request. |
| `ok`, `error` | Report success or a problem. |
| `hello`, `bye`, `cancel` | Greet a participant, end communication, or request cancellation. |

```cbcl
(tell (@alice @bob) "Ready" :thread "friday" :sender @carol :caused-by begin)
```

The recipient position follows the verb. It accepts one address or a nonempty list of addresses. The parser stores a recipient group as a set.

The first remaining positional value is the content. More positional arguments and keyword pairs are parameters. An address can be a keyword value. A bare address in a subsequent positional slot is an error.

Each keyword must have a value. A duplicate keyword at the same level causes an error. Three keywords have dedicated fields:

| Keyword | Value |
|---|---|
| `:thread` | A string or symbol that identifies the conversation. |
| `:sender` | The sender identifier. The receiving host must authenticate the sender independently. |
| `:caused-by` | `begin`, one predecessor address, or a nonempty list of predecessor addresses. |

Stateful acts also use fields such as `:from`, `:clock`, and `:replaces`. Their meaning comes from the relevant act and state rules. Use the intent binder to supply causal and replacement references. A wire content address starts with `f1220` and has 64 more lowercase hexadecimal digits.

## Dialect scope and meta operations

| Form | Use |
|---|---|
| `(lang name message)` | Select the dialect for the inner message. A custom verb must have a dialect scope. |
| `(meta (query expression))` | Ask about a capability or definition. |
| `(meta (define …))` | Carry a definition as the meta operation. |
| `(meta (teach @peer definition))` | Send a definition to a participant. The receiving host can accept or refuse installation. |

```cbcl
(meta (teach @bob
  (define greeting (cbcl) @alice
    (extend greet (to) (tell to "Hello")))))
```

After adoption, a sender can use the new verb:

```cbcl
(lang greeting (greet @bob))
```

## Wrapper forms

The inner message must be the last element. Put wrapper parameters before it. A wrapper preserves an enclosing dialect scope. A nested `lang` selects its own dialect.

| Head | Purpose |
|---|---|
| `envelope` | Carry routing information around a message. An explicit outer `:to` gives the routing audience. |
| `signed` | Carry signature material for an inner message. The host must check the signature with the applicable key and signature discipline. |
| `with-limits` | Carry limits with an inner message. The dialect also has installation limits. |
| `with-roles` | Carry a cast in the root of a thread. An optional `:dialect` field pins the dialect address. |

```cbcl
(envelope :to @archive (tell @bob "Ready"))
```

A redacted envelope is a separate evidence format. It can give the verifier authenticated header fields for a causal check. A header check uses no payload. To examine the payload, the receiver must have the full message. The [canonical encoding reference](https://github.com/anuna-research/cbcl-rs/blob/v0.3.1/docs/reference/canonical-encoding.md) specifies message addresses and the signature inputs for each discipline.
