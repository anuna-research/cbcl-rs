# Shapes and types

A shape specifies which fields a verb requires and which values each field accepts. A named type lets several shapes use the same constraint.

```cbcl
(define parcel-label (cbcl) @warehouse
  (type label (string (length (>= 1) (<= 8)) (matches "[A-Z]+")))
  (extend mark (to code) (tell to :code code))
  (shape mark
    (require :code label)
    (optional :priority (one-of "normal" "urgent") (default "normal"))))
```

The code `"AB"` satisfies the label contract. The code `"Ab"` fails the pattern. The code `"ABCDEFGHI"` exceeds the length limit.

## Field rules

| Form | Meaning |
|---|---|
| `(require :key type)` | The field must exist. Its value must satisfy the type. |
| `(optional :key type)` | If the field exists, its value must satisfy the type. |
| `(optional :key type (default value))` | Declare a default for the optional field. The default must satisfy its contract. |
| `(max-depth n)` | Set a depth limit for this shape. |

The type is optional in a field rule. Child rules can follow the type and any default. For example, `(require :details list (require :code string))` checks a field inside the details list.

## Built-in types

| Type | Accepted values |
|---|---|
| `integer`, `nonnegative` | Signed 64-bit integers. The second type requires zero or greater. |
| `float`, `decimal` | Finite binary64 and exact decimal values, respectively. |
| `number` | Integer, float, or decimal values. |
| `string`, `symbol`, `keyword`, `bool`, `list` | The corresponding CBCL value. |
| `hlc` | A string with the canonical hybrid logical clock format, such as `"hlc-0000000000000001-00000000"`. |

See [[syntax|Text and values]] for the literal forms.

## Type expressions

| Expression | Meaning |
|---|---|
| `(one-of "red" "blue")` | Accept one of the listed scalar literals. A symbol here is a literal. |
| `(integer (> 0) (<= 20))` | Apply all numeric comparisons. Numeric bases are `number`, `integer`, `float`, and `decimal`. |
| `(string (matches "[A-Z]+"))` | Match the entire string with an I-Regexp pattern. |
| `(string (length (<= 32)))` | Count Unicode scalar values in a string. |
| `(list (length (>= 1)))` | Count elements in a list. |
| `(and a b)`, `(or a b)` | Require all alternatives or at least one alternative, respectively. Each form requires at least two expressions. |

Length and numeric bounds use `<`, `<=`, `>`, or `>=`. Length bounds require nonnegative integers. A local type name starts with a lowercase letter. It can contain lowercase letters, digits, and hyphens, up to 48 characters. Built-in names and reserved type operators are unavailable as local names.

A shape checks the message fields. A [[state-language|state domain]] can also restrict which values contribute to a projection. For example, a choice can be a valid string but absent from the poll options.
