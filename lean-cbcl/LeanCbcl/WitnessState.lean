import LeanCbcl.StateKeywordExtraction
import LeanCbcl.WitnessLanguage
import LeanCbcl.WitnessFrom

/-!
# Typed state as witness input

A cut retains its source schema even for the empty set. The language receives
CBCL values after the provenance check. The adapter here models the Spindle
symbol and integer fragment. Other languages can choose other target types.
-/
set_option autoImplicit false
namespace CBCL.Witness.StateInput
open State StateKeywordExtraction VerificationResult

/-- A genuine agent symbol survives extraction from unique, non-routing fields. -/
theorem extract_key (rows : Rows) (unique : Unique rows) (field key : String)
    (member : (field,.atom (.symbol key)) ∈ dataRows rows)
    (validKey : InstalledSyntax.addressSymbol key = true) :
    (fields rows).lookup field = some (.agentKey key) := by
  apply lookup_member _ (fields_unique rows unique)
  apply field_member rows field _ _ member
  simp [decode,scalar,validKey,Scalar.toVal]

/-- Quoting an identifier changes its type even when its bytes are identical. -/
theorem text_ne_key (text key : String) :
    decode (.atom (.str text)) ≠ some (.agentKey key) := by
  simp [decode,scalar,Scalar.toVal]

/-- Source element types. Other includes types with no Spindle representation. -/
inductive Column where
  | agentKey | integer | text | boolean | other
  deriving DecidableEq, Repr

/-- The unary predicate's parameter sort in Spindle. -/
inductive Parameter where
  | symbol | integer | any
  deriving DecidableEq, Repr

/-- The source declaration determines admissibility even without rows. -/
def compatible : Column → Parameter → Bool
  | .agentKey, .symbol | .agentKey, .any | .integer, .integer | .integer, .any => true
  | _, _ => false

/-- Conversion on validated state, including the adapter's per-symbol byte limit.
Integers in folded scalar sets come from wire integers. -/
def convert : Column → Val → Option Atom
  | .agentKey, .agentKey key =>
    if key != "" && key.toUTF8.size ≤ 4096 then some (.symbol key) else none
  | .integer, .int n =>
    if -(2^63) ≤ n ∧ n < 2^63 then some (.num n) else none
  | _, _ => none

/-- The same operation applies to pinned sets and bound thread cuts. -/
def adapt (c : Column) (s : Parameter) (rows : List Val) : Option (List Atom) :=
  if compatible c s then rows.mapM (convert c) else none

theorem symbol_iff (c : Column) (v : Val) (k : String) :
    convert c v = some (.symbol k) ↔
      c = .agentKey ∧ v = .agentKey k ∧ k ≠ "" ∧ k.toUTF8.size ≤ 4096 := by
  cases c <;> cases v <;> simp [convert] <;> grind

theorem integer_iff (c : Column) (v : Val) (n : Int) :
    convert c v = some (.num n) ↔
      c = .integer ∧ v = .int n ∧ -(2^63) ≤ n ∧ n < 2^63 := by
  cases c <;> cases v <;> simp [convert] <;> grind

theorem incompatible (c : Column) (s : Parameter) (rows : List Val)
    (bad : compatible c s = false) : adapt c s rows = none := by
  simp [adapt,bad]

theorem empty_iff (c : Column) (s : Parameter) :
    adapt c s [] = some [] ↔ compatible c s = true := by
  simp [adapt]

private theorem map_member (c : Column) (rows : List Val) (out : List Atom)
    (ok : rows.mapM (convert c) = some out) (a : Atom) :
    a ∈ out ↔ ∃ v ∈ rows, convert c v = some a := by
  induction rows generalizing out with
  | nil => simp at ok; subst out; simp
  | cons v vs ih =>
    cases h : convert c v with
    | none => simp [List.mapM_cons,h] at ok
    | some b =>
      cases t : vs.mapM (convert c) with
      | none => simp [List.mapM_cons,h,t] at ok
      | some bs =>
        simp [List.mapM_cons,h,t] at ok
        subst out
        rw [List.mem_cons, ih bs t]
        simp only [List.mem_cons]
        grind

/-- A successful import is exact for every atom, regardless of row order
or duplicates. A failed conversion never exposes a partial result. -/
theorem adapt_iff (c : Column) (s : Parameter) (rows : List Val) (out : List Atom)
    (ok : adapt c s rows = some out) (a : Atom) :
    a ∈ out ↔ ∃ v ∈ rows, convert c v = some a := by
  unfold adapt at ok
  split at ok
  · exact map_member c rows out ok a
  · contradiction

/-- A complete key column requires no user-authored coercion. Every key
in the adapter's byte budget is preserved, including its entire identifier. -/
theorem key_column (keys : List String)
    (bounded : ∀ k ∈ keys, k ≠ "" ∧ k.toUTF8.size ≤ 4096) :
    adapt .agentKey .symbol (keys.map Val.agentKey) = some (keys.map Atom.symbol) := by
  simp only [adapt,compatible,if_true]
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    have bound := bounded k (by simp)
    have tail := ih (fun s hs => bounded s (by simp [hs]))
    have ok : convert .agentKey (.agentKey k) = some (.symbol k) :=
      (symbol_iff _ _ _).mpr ⟨rfl,rfl,bound⟩
    simp [List.mapM_cons,ok,tail]

/-- The accepted contributions give a concrete enumeration satisfying
the membership invariant of the sorted and deduplicated native set. -/
theorem enumerate (verb field : String) (history : List Act) (v : Val) :
    v ∈ (acts verb history).filterMap (fun a => a.get field) ↔
      setUnion verb field history v = true := by
  simp [setUnion,has,List.mem_filterMap]

/-- Adapter correctness composed with CBCL's actual set-union fold.
Parametering and deduplication may choose any enumeration with these members. -/
theorem set_union_iff (verb field key : String) (history : List Act)
    (c : Column) (s : Parameter) (rows : List Val) (out : List Atom)
    (folded : ∀ v, v ∈ rows ↔ setUnion verb field history v = true)
    (ok : adapt c s rows = some out) :
    .symbol key ∈ out ↔ c = .agentKey ∧ setUnion verb field history (.agentKey key) = true ∧
      key ≠ "" ∧ key.toUTF8.size ≤ 4096 := by
  simp only [adapt_iff c s rows out ok, symbol_iff, folded]
  grind

/-- No successful adapter run can manufacture a key from a text-only
column, even if its contents happen to resemble valid identifiers. -/
theorem text_rejected (s : Parameter) (rows : List Val) :
    adapt .text s rows = none := by
  apply incompatible
  cases s <;> rfl

/-- A language can query the typed cut only after provenance and conversion
both succeed. The final judgement is supplied by the language. -/
def verify (p : Threads.Projection) (lookup : String → Option Threads.Projection)
    (c : Column) (s : Parameter) (rows : List Val) (run : List Atom → VerificationResult) :
    VerificationResult :=
  match Threads.read p lookup with
  | unknown => unknown
  | violation => violation
  | valid => match adapt c s rows with
    | none => violation
    | some facts => run facts

theorem valid_iff (p : Threads.Projection) (lookup : String → Option Threads.Projection)
    (c : Column) (s : Parameter) (rows : List Val) (run : List Atom → VerificationResult) :
    verify p lookup c s rows run = valid ↔
      lookup p.pin = some p ∧ ∃ facts, adapt c s rows = some facts ∧ run facts = valid := by
  rw [← Threads.read_iff]
  unfold verify
  cases Threads.read p lookup <;> cases adapt c s rows <;> simp

theorem missing (p : Threads.Projection) (lookup : String → Option Threads.Projection)
    (c : Column) (s : Parameter) (rows : List Val) (run : List Atom → VerificationResult)
    (absent : lookup p.pin = none) : verify p lookup c s rows run = unknown := by
  simp [verify,Threads.read,absent]

/-- One Spindle predicate consumes the typed column under its local name.
The language receives no thread lookup function. -/
def predicate (name : String) (sort : Parameter) (run : List Atom → VerificationResult)
    (inputs : From.Inputs (Column × List Val)) : VerificationResult :=
  match inputs.lookup name with
  | none => violation
  | some (c,vs) => match adapt c sort vs with
    | none => violation
    | some facts => run facts

/-- Refactoring a single typed thread read through shared binding preserves
all three verdicts for any local name, payload, sort and engine. -/
theorem bound_eq_verify (name : String) (p : Threads.Projection)
    (cuts : From.Cuts (Column × List Val)) (c : Column) (vs : List Val)
    (payload : ∀ v origin, cuts p.pin = some (v,origin) → v = (c,vs))
    (s : Parameter) (run : List Atom → VerificationResult) :
    From.dispatch (From.rows cuts [(name,.thread p)]) (predicate name s run) =
      verify p (fun k => (cuts k).bind Prod.snd) c s vs run := by
  cases h : cuts p.pin with
  | none => simp [From.dispatch,From.rows,From.resolve,From.native,verify,Threads.read,h]
  | some pair =>
    obtain ⟨v,o⟩ := pair
    have eq := payload v o h
    subst v
    cases o with
    | none => simp [From.dispatch,From.rows,From.resolve,From.native,verify,Threads.read,h]
    | some q =>
      by_cases same : q = p <;>
        simp [From.dispatch,From.rows,From.resolve,From.native,verify,Threads.read,h,same,predicate]

end CBCL.Witness.StateInput
