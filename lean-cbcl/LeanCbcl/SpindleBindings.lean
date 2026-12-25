import LeanCbcl.WitnessLanguage
import LeanCbcl.Keyword

/-!
# Typed Spindle query variables

At the decoded request boundary, every value retains its tag. A list is
represented by none, and a multicast audience has no single recipient.
Decimal text and finite binary64 bits come from the native decoder. The
adapter only interns these values. It performs no numeric conversions.
-/
set_option autoImplicit false
namespace CBCL.Witness.Spindle
open BoundaryCanonical VerificationResult Language

/-- The seven scalar tags carried by the guest ABI. -/
inductive Kind where
  | symbol | integer | text | boolean | keyword | decimal | float
  deriving DecidableEq, Repr

/-- Native atoms after canonical decoding. -/
inductive Value where
  | symbol (s : String)
  | integer (n : Int64)
  | text (s : String)
  | boolean (b : Bool)
  | keyword (s : String)
  | decimal (canonical : String)
  | float (bits : UInt64)
  deriving DecidableEq, Repr

/-- Preserve the scalar tag even in an untyped predicate. -/
def kind : Value → Kind
  | .symbol _ => .symbol
  | .integer _ => .integer
  | .text _ => .text
  | .boolean _ => .boolean
  | .keyword _ => .keyword
  | .decimal _ => .decimal
  | .float _ => .float

/-- The bound on a variable-size atom counts bytes. -/
def bounded : Value → Bool
  | .symbol s | .keyword s => !s.isEmpty && s.utf8ByteSize ≤ 4096
  | .text s | .decimal s => decide (s.utf8ByteSize ≤ 4096)
  | _ => true

/-- None is the any sort. It preserves the original atom. -/
abbrev SortTag := Option Kind

/-- The adapter can only observe the authenticated signer and, for acts,
the single-recipient position, thread and recognised parameters. -/
structure Context where
  /-- The signer's identifier from the authenticated envelope. -/
  signer : String
  /-- False denotes the cast obligation. -/
  act : Bool
  /-- The single-address syntax only. -/
  recipient : Option String
  /-- Normalised identifier from the act. -/
  thread : Option String
  /-- Complete parameter pairs, including non-scalar values. -/
  params : List (Piece (Option Value))

/-- Count all occurrences, so a second list-valued field cannot be ignored. -/
def occurrences (c : Context) (k : String) : List (Option Value) :=
  (fields c.params).filterMap (fun row => if row.1 = k then some row.2 else none)

/-- Read a unique application field without interpreting its contents. -/
def field (c : Context) (k : String) : Option Value :=
  if c.act && Keywords.application k then
    match occurrences c k with
    | [v] => v
    | _ => none
  else none

theorem field_iff (c : Context) (k : String) (v : Value) :
    field c k = some v ↔
      c.act = true ∧ Keywords.application k = true ∧ occurrences c k = [some v] := by
  unfold field
  split
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    cases h' : occurrences c k with
    | nil => simp [a,b]
    | cons x xs => cases xs <;> simp [a,b]
  · rename_i h
    simp [Bool.and_eq_true] at h
    simp; grind

theorem reserved_hidden (c : Context) (k : String) (h : Keywords.application k = false) :
    field c k = none := by simp [field, h]

theorem field_permutation (c : Context) (ps : List (Piece (Option Value))) (k : String)
    (same : (fields c.params).Perm (fields ps)) :
    field { c with params := ps } k = field c k := by
  have perm : (occurrences c k).Perm (occurrences {c with params := ps} k) :=
    same.filterMap _
  have equiv (v : Value) :
      field {c with params := ps} k = some v ↔ field c k = some v := by
    rw [field_iff, field_iff]
    apply and_congr_right'
    apply and_congr_right'
    constructor
    · intro h
      exact List.perm_singleton.mp (h ▸ perm)
    · intro h
      exact List.perm_singleton.mp (h ▸ perm.symm)
  exact Option.ext fun v => equiv v

/-- The same source classification is used for static and dynamic checks. -/
inductive Source where
  | signer | recipient | thread | field (name : String)

/-- Only the signer is shared with cast checks. The explicit field prefix
disambiguates the recipient keyword. -/
def source (act : Bool) (slot : String) : Option Source :=
  if slot = "?signer" then some .signer
  else if !act then none
  else if slot = "?recipient" then some .recipient
  else if slot = "?thread" then some .thread
  else do
    let name := (← slot.dropPrefix? "?").toString
    let key := ((name.dropPrefix? "field.").map (·.toString)).getD name
    if Keywords.application key then some (.field key) else none

/-- Read data only after a variable has resolved in its scope. -/
def read (c : Context) (slot : String) : Option Value :=
  match source c.act slot with
  | some .signer => some (.symbol c.signer)
  | some .recipient => c.recipient.map Value.symbol
  | some .thread => c.thread.map Value.text
  | some (.field key) => field c key
  | none => none

theorem cast_only_signer (c : Context) (h : c.act = false) (x : String)
    (other : x ≠ "?signer") : read c x = none := by simp [read, source, h, other]

theorem signer (c : Context) : read c "?signer" = some (.symbol c.signer) := by
  simp [read, source]

theorem recipient (c : Context) (h : c.act = true) :
    read c "?recipient" = c.recipient.map Value.symbol := by simp [read, source,h]

theorem thread (c : Context) (h : c.act = true) :
    read c "?thread" = c.thread.map Value.text := by simp [read, source,h]

/-- One resolved query variable and its required sort. -/
abbrev Slot := String × SortTag

/-- Fail on a missing input, a resource violation or a type mismatch. -/
def bind (c : Context) (x : Slot) : Option Value := do
  let v ← read c x.1
  if bounded v && (x.2.isNone || x.2 == some (kind v)) then some v else none

/-- Declarative relation between a source variable and a grounded atom. -/
def Supplies (c : Context) (x : Slot) (v : Value) : Prop :=
  read c x.1 = some v ∧ bounded v = true ∧ (x.2 = none ∨ x.2 = some (kind v))

theorem bind_iff (c : Context) (x : Slot) (v : Value) :
    bind c x = some v ↔ Supplies c x v := by
  cases h : read c x.1 with
  | none => simp [bind, Supplies,h]
  | some a =>
    cases t : x.2 <;> simp [bind, Supplies,h,t] <;> grind

theorem exact_kind (c : Context) (slot : String) (ty : Kind) (v : Value)
    (bound : bind c (slot, some ty) = some v) : kind v = ty := by
  have h := ((bind_iff _ _ _).mp bound).2.2
  simpa [eq_comm] using h

theorem bind_permutation (c : Context) (ps : List (Piece (Option Value))) (x : Slot)
    (same : (fields c.params).Perm (fields ps)) :
    bind { c with params := ps } x = bind c x := by
  unfold bind read
  cases e : source c.act x.1 with
  | none => rfl
  | some src => cases src <;> simp [field_permutation c ps _ same]

/-- Variable resolution is all-or-nothing, with no defaults. -/
theorem ground_iff (c : Context) (xs : List Slot) (vs : List Value) :
    xs.mapM (bind c) = some vs ↔ List.Forall₂ (Supplies c) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp <;> exact fun h => nomatch h
  | cons x xs ih =>
    cases vs <;> simp [List.mapM_cons, Option.bind_eq_some_iff, List.forall₂_cons, bind_iff, ih]
    exact fun h => nomatch h

/-- Ground before classifying the engine's conclusion stream. -/
def check (c : Context) (xs : List Slot) (engine : List Value → List Observation) :
    VerificationResult :=
  match xs.mapM (bind c) with
  | none => violation
  | some vs => native ((engine vs).foldl scan 0)

/-- Participants running the same policy agree on all three outcomes when
their decoded requests agree on the inputs read by the query. As with
`check`, this assumes faithful grounding and completed execution. -/
theorem participant_agreement (left right : Context) (xs : List Slot)
    (engine : List Value → List Observation)
    (same : ∀ x ∈ xs, read left x.1 = read right x.1) :
    check left xs engine = check right xs engine := by
  have eq : xs.mapM (bind left) = xs.mapM (bind right) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have head : bind left x = bind right x := by
        simp only [bind, same x (by simp)]
      have tail := ih (fun y hy => same y (by simp [hy]))
      simp only [List.mapM_cons, head, tail]
  simp only [check, eq]

/-- A valid result requires both correctly typed inputs and an unopposed
positive conclusion. This assumes the grounded engine returned normally. -/
theorem check_iff (c : Context) (xs : List Slot) (engine : List Value → List Observation) :
    check c xs engine = valid ↔
    ∃ vs, List.Forall₂ (Supplies c) xs vs ∧ Permitted (engine vs) := by
  cases h : xs.mapM (bind c) <;>
    simp [check, ← ground_iff, h, rust_verdict_eq, verdict_iff]

end CBCL.Witness.Spindle
