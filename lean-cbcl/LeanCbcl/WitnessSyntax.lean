import LeanCbcl.InstalledLexer

/-!
# Structural witness grammar

The finite sibling state tracks the residual production of a list and its
overlapping uses as a parameter list, profile form or evidence row. The stack
alone retains enclosing lists. Names, arities of declared predicates, scope,
binding, resource bounds, header keywords, context leaf names, pin contents
and truth are checked after recognition. Both surface and canonical forms
use this recogniser. A direct call has the same argument grammar as a named
canonical call. An opaque theory proposition is a single headed list.
-/
set_option autoImplicit false
namespace CBCL.WitnessSyntax
open FormalLanguage

/-- Finite atom classes, with exact spellings only for witness heads and cast. -/
inductive Tag where
  | scalar
  | text
  | keyword
  | symbol
  | allOf
  | anyOf
  | every
  | distinct
  | verify
  | member
  | equal
  | key
  | field
  | content
  | count
  | role
  | cast
  | act
  | witness
  | set
  | predicate
  | snapshot
  | inlineObj
  | ref
  | lang
  | theory
  | context
  | literal
  deriving DecidableEq, Repr

/-- All Tag constructors, in table order. -/
def Tag.values : List Tag :=
  [.scalar, .text, .keyword, .symbol, .allOf, .anyOf, .every, .distinct, .verify, .member,
   .equal, .key, .field, .content, .count, .role, .cast, .act, .witness, .set, .predicate,
   .snapshot, .inlineObj, .ref, .lang, .theory, .context, .literal]

/-- The decoder retracts the finite representation on every constructor. -/
def Tag.codec : FiniteCodec Tag where
  size := values.length
  positive := by decide
  encode x := ⟨values.idxOf x, List.idxOf_lt_length_iff.mpr (by cases x <;> decide)⟩
  decode i := values[i.val]
  decode_encode x := by cases x <;> rfl

/-- Residual list productions. A complete production can also accept more siblings. -/
inductive Phase where
  | start
  | bad
  | combine
  | oneArg
  | many
  | binderEvery
  | binderDistinct
  | everyDomain
  | distinctDomain
  | everyBody
  | distinctBody
  | verifier
  | arguments
  | memberTerm
  | setName
  | left
  | right
  | keyArg
  | fieldArg
  | fieldKey
  | contentKey
  | collection
  | roleArg
  | actArg
  | setArg
  | setItems
  | literals
  | snapArg
  | predName
  | params
  | options
  | target
  | condition
  | inlineArg
  | refArg
  | domain
  | scope
  | term
  | rule
  | decl
  | snap
  | object
  | soleRule
  | soleDecl
  | soleData
  | langName
  | langBody
  | language
  | theoryName
  | goalOrArgs
  | contextArg
  | actPath
  | pinValue
  | fuelKey
  | fuelValue
  deriving DecidableEq, Repr

/-- All Phase constructors, in table order. -/
def Phase.values : List Phase :=
  [.start, .bad, .combine, .oneArg, .many, .binderEvery, .binderDistinct, .everyDomain,
   .distinctDomain, .everyBody, .distinctBody, .verifier, .arguments, .memberTerm, .setName,
   .left, .right, .keyArg, .fieldArg, .fieldKey, .contentKey, .collection, .roleArg, .actArg,
   .setArg, .setItems, .literals, .snapArg, .predName, .params, .options, .target, .condition,
   .inlineArg, .refArg, .domain, .scope, .term, .rule, .decl, .snap, .object, .soleRule,
   .soleDecl, .soleData, .langName, .langBody, .language, .theoryName, .goalOrArgs,
   .contextArg, .actPath, .pinValue, .fuelKey, .fuelValue]

/-- The decoder retracts the finite representation on every constructor. -/
def Phase.codec : FiniteCodec Phase where
  size := values.length
  positive := by decide
  encode x := ⟨values.idxOf x, List.idxOf_lt_length_iff.mpr (by cases x <;> decide)⟩
  decode i := values[i.val]
  decode_encode x := by cases x <;> rfl

/-- Overlapping list properties for parameter lists, profiles and evidence rows. -/
inductive Aux where
  | empty
  | one
  | names
  | rowKey
  | rowValue
  | profile
  | rows
  | other
  deriving DecidableEq, Repr

/-- All Aux constructors, in table order. -/
def Aux.values : List Aux :=
  [.empty, .one, .names, .rowKey, .rowValue, .profile, .rows, .other]

/-- The decoder retracts the finite representation on every constructor. -/
def Aux.codec : FiniteCodec Aux where
  size := values.length
  positive := by decide
  encode x := ⟨values.idxOf x, List.idxOf_lt_length_iff.mpr (by cases x <;> decide)⟩
  decode i := values[i.val]
  decode_encode x := by cases x <;> rfl

/-- Exact spellings read by both the scalar lexer and the AST classifier. -/
def heads : List (String × Tag) :=
  [("all", .allOf),
   ("any", .anyOf),
   ("every", .every),
   ("distinct", .distinct),
   ("verify", .verify),
   ("member", .member),
   ("=", .equal),
   ("key", .key),
   ("field", .field),
   ("content", .content),
   ("count", .count),
   ("role", .role),
   ("cast", .cast),
   ("act", .act),
   ("witness", .witness),
   ("set", .set),
   ("predicate", .predicate),
   ("snapshot", .snapshot),
   ("inline", .inlineObj),
   ("ref", .ref),
   ("lang", .lang), ("theory", .theory),
   ("context", .context), ("literal", .literal)]

/-- Every remaining symbol, including a variable, has the same syntactic class. -/
def classify : Atom → Tag
  | .symbol s => (heads.lookup s).getD .symbol
  | .str _ => .text
  | .keyword _ => .keyword
  | _ => .scalar

/-- Summary of a sequence of siblings. -/
abbrev Frame := Phase × Aux

/-- Syntax recognisers have no depth limit or unbounded counters. -/
def frames := Phase.codec.product Aux.codec

/-- Empty forest, used after each opening delimiter. -/
def start : Frame := (.start, .empty)

/-- One completed child, with atoms distinguished from every list. -/
inductive Child where
  | atom (tag : Tag)
  | node (frame : Frame)

private def Child.symbol : Child → Bool
  | .atom .keyword | .atom .text | .atom .scalar | .node _ => false
  | _ => true

private def Child.keyword : Child → Bool
  | .atom .keyword => true
  | _ => false

private def Child.text : Child → Bool
  | .atom .text => true
  | _ => false

private def Child.domain : Child → Bool
  | .atom .cast | .node (.domain, _) => true
  | _ => false

private def Child.scope : Child → Bool
  | .node (.scope, _) => true
  | x => x.symbol

private def Child.term : Child → Bool
  | .atom _ | .node (.term, _) | .node (.contentKey, _) => true
  | _ => false

private def Child.rule : Child → Bool
  | .node (.goalOrArgs, _) | .node (.rule, _) | .node (.many, _) | .node (.arguments, _) => true
  | _ => false

private def Child.params : Child → Bool
  | .node (_, .empty) | .node (_, .one) | .node (_, .names) => true
  | _ => false

private def Child.profile : Child → Bool
  | .node (_, .empty) | .node (_, .rows) | .node (_, .other) | .atom _ => false
  | _ => true

private def Child.row : Child → Bool
  | .node (_, .one) | .node (_, .rowValue) => true
  | _ => false

private def auxStep (s : Aux) (x : Child) : Aux :=
  match s with
  | .empty => if x.symbol then .one else if x.row then .rows else .other
  | .one => if x.symbol then .names else if x.keyword then .rowKey else .profile
  | .names => if x.symbol then .names else .profile
  | .rowKey => .rowValue
  | .rowValue => if x.keyword then .rowKey else .profile
  | .rows => if x.row then .rows else .other
  | .profile => .profile
  | .other => .other

private def first : Child → Phase
  | .atom .allOf | .atom .anyOf => .combine
  | .atom .every => .binderEvery
  | .atom .distinct => .binderDistinct
  | .atom .verify => .verifier
  | .atom .symbol => .goalOrArgs
  | .atom .context => .contextArg
  | .atom .literal => .fieldKey
  | .atom .member => .memberTerm
  | .atom .equal => .left
  | .atom .key => .keyArg
  | .atom .field => .fieldArg
  | .atom .content => .contentKey
  | .atom .count => .collection
  | .atom .act => .actArg
  | .atom .role => .roleArg
  | .atom .set => .setArg
  | .atom .snapshot => .snapArg
  | .atom .predicate => .predName
  | .atom .witness => .target
  | .atom .inlineObj => .inlineArg
  | .atom .ref => .refArg
  | .atom .lang => .langName
  | .atom .theory => .theoryName
  | .node (.decl, _) | .node (.setItems, _) | .node (.literals, _) => .soleDecl
  | .node (.object, _) | .node (_, .empty) | .node (_, .rows) => .soleData
  | x => if x.rule then .soleRule else .bad

private def next (s : Phase) (x : Child) : Phase :=
  match s with
  | .start => first x
  | .combine => if x.rule then .oneArg else .bad
  | .oneArg | .many => if x.rule then .many else .bad
  | .binderEvery => if x.symbol then .everyDomain else .bad
  | .binderDistinct => if x.symbol then .distinctDomain else .bad
  | .everyDomain => if x.domain then .everyBody else .bad
  | .distinctDomain => if x.domain then .distinctBody else .bad
  | .everyBody => if x.rule then .rule else .bad
  | .distinctBody | .right => if x.term then .rule else .bad
  | .verifier => if x.symbol then .goalOrArgs else .bad
  | .goalOrArgs => if x.term then .arguments else if x.profile then .rule else .bad
  | .arguments => if x.term then .arguments else .bad
  | .memberTerm => if x.term then .setName else .bad
  | .setName => if x.symbol then .rule else .bad
  | .left => if x.term then .right else .bad
  | .keyArg => if x.symbol then .term else .bad
  | .fieldArg => if x.symbol then .fieldKey else .bad
  | .fieldKey | .contentKey => if x.keyword then .term else .bad
  | .contextArg => match x with
    | .atom .act => .actPath
    | _ => .bad
  | .actPath => if x.symbol then .term else .bad
  | .collection => if x.domain then .term else .bad
  | .roleArg => if x.symbol then .domain else .bad
  | .actArg => if x.symbol then .scope else .bad
  | .setArg => if x.symbol then .setItems else .bad
  | .setItems => match x with
    | .atom _ => .literals
    | .node (.snap, _) => .decl
    | _ => .bad
  | .literals => match x with
    | .atom _ => .literals
    | _ => .bad
  | .snapArg => if x.text then .snap else .bad
  | .predName => if x.symbol then .params else .bad
  | .params => if x.params then .options else .bad
  | .theoryName => if x.symbol then .options else .bad
  | .options => match x with
    | .node (.language, _) => .decl
    | _ => .bad
  | .target => if x.scope then .condition else .bad
  | .condition => if x.rule then .decl else .bad
  | .inlineArg => .object
  | .refArg => if x.text then .object else .bad
  | .langName => if x.symbol then .langBody else .bad
  | .langBody => if x.keyword then .pinValue else if x.profile then .language else .bad
  | .pinValue => if x.text then .fuelKey else .bad
  | .fuelKey => if x.keyword then .fuelValue else .bad
  | .fuelValue => match x with
    | .atom .scalar => .language
    | _ => .bad
  | .language => if x.profile then .language else .bad
  | _ => .bad

/-- Consume one child with constant finite control. -/
def advance (s : Frame) (x : Child) : Frame := (next s.1 x, auxStep s.2 x)

/-- Each entry accepts exactly one complete expression. -/
inductive Entry where
  | declaration
  | obligation
  | evidence
  deriving DecidableEq, Repr

/-- End-of-input check. Multiple top-level expressions always fail. -/
def accept (entry : Entry) (s : Frame) : Bool :=
  match entry with
  | .declaration => s.1 == .soleDecl
  | .obligation => s.1 == .soleRule
  | .evidence => s.1 == .soleData

/-- Finite bottom-up witness grammar. -/
def grammar (entry : Entry) : SummaryGrammar Tag Frame where
  empty := start
  atom s a := advance s (.atom a)
  list s t := advance s (.node t)
  accept := accept entry

/-- A real-time deterministic pushdown certificate for every token word,
including lexical-class words that have no syntax tree. -/
def witnessGrammarDCFL (entry : Entry) : IsRealtimeDCFL ((grammar entry).language Tag.codec) :=
  (grammar entry).isRealtimeDCFL Tag.codec frames

end CBCL.WitnessSyntax
