import LeanCbcl.InstalledLexer

/-! # Witness headers with arbitrary balanced policy data

This recognises just the framing. Target resolution, uniqueness, digest
validation, resource limits and verifier semantics are separate checks.
-/
set_option autoImplicit false
namespace CBCL.WitnessSyntax
open FormalLanguage

/-- The two group heads have identical framing. -/
inductive Tag where
  | scalar | text | keyword | symbol | witness | lang | pin | connective
  deriving DecidableEq, Repr

/-- The complete lexical alphabet. -/
def Tag.values : List Tag := [.scalar, .text, .keyword, .symbol, .witness, .lang, .pin, .connective]

/-- The decoder retracts the finite representation on every constructor. -/
def Tag.codec : FiniteCodec Tag where
  size := values.length
  positive := by decide
  encode x := ⟨values.idxOf x, List.idxOf_lt_length_iff.mpr (by cases x <;> decide)⟩
  decode i := values[i.val]
  decode_encode x := by cases x <;> rfl

/-- Names recognised when reading a list head. -/
def heads : List (String × Tag) := [("witness", .witness), ("lang", .lang), ("and", .connective), ("or", .connective)]

/-- No inspection of verifier-specific names. -/
def classify : Atom → Tag
  | .symbol s => (heads.lookup s).getD .symbol
  | .str _ => .text
  | .keyword k => if k == "pin" then .pin else .keyword
  | _ => .scalar

/-- Residual productions for a sequence of siblings. -/
inductive Frame where
  | start | target | body | name | pin | digest | policy | group | operands | complete | single | other | bad
  deriving DecidableEq, Repr

/-- Finite frame alphabet. -/
def Frame.values : List Frame :=
  [.start,.target,.body,.name,.pin,.digest,.policy,.group,.operands,.complete,.single,.other,.bad]

/-- Frames are sufficient for both stack symbols and control states. -/
def frames : FiniteCodec Frame where
  size := Frame.values.length
  positive := by decide
  encode x := ⟨Frame.values.idxOf x, List.idxOf_lt_length_iff.mpr (by cases x <;> decide)⟩
  decode i := Frame.values[i.val]
  decode_encode x := by cases x <;> rfl

/-- Empty sibling summary. -/
def start : Frame := .start

/-- Nested lists are already summarised when the parent resumes. -/
inductive Child where
  | atom (tag : Tag)
  | node (summary : Frame)

/-- The policy state accepts every remaining child, including nested lists. -/
def advance : Frame → Child → Frame
  | .start, .atom .witness => .target
  | .start, .atom .lang => .name
  | .start, .atom .connective => .group
  | .start, .node .complete => .single
  | .start, _ => .other
  | .target, .atom .symbol => .body
  | .target, .atom .lang => .body
  | .target, .atom .witness => .body
  | .target, .atom .connective => .body
  | .body, .node .policy | .body, .node .operands => .complete
  | .group, .node .policy | .group, .node .operands => .operands
  | .operands, .node .policy | .operands, .node .operands => .operands
  | .name, .atom .connective => .pin
  | .name, .atom .symbol => .pin
  | .name, .atom .lang => .pin
  | .name, .atom .witness => .pin
  | .pin, .atom .pin => .digest
  | .digest, .atom .text => .policy
  | .policy, _ => .policy
  | _, _ => .bad

/-- Entry points for one clause or one arbitrary attachment. -/
inductive Entry where
  | declaration
  | evidence
  deriving DecidableEq, Repr

/-- Exactly one complete form. -/
def accept (entry : Entry) (s : Frame) : Bool :=
  match entry with
  | .declaration => s == .single
  | .evidence => s == .single || s == .target || s == .name || s == .group || s == .other

/-- Once the verifier header is recognised, no child can change its status. -/
theorem policy_body (xs : List Child) : xs.foldl advance .policy = .policy := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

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
