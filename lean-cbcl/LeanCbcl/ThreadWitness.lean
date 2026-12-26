import LeanCbcl.Witness

/-!
# Inline CBCL transcript replay

Roots represent authenticated nomination addresses, with equality reflected
faithfully. The active stack is innermost first. A new source starts a fresh
local admission order. Causal dependencies in that order point strictly
backwards. Only checks actually required for the chosen derivation are edges.
Sibling branches can share the same source. This model abstracts signature
checking, parsing, ordinary admission and the typed state fold.
-/
set_option autoImplicit false
namespace CBCL.ThreadWitness
open VerificationResult

/-- An abstract content address of a sealed nomination. -/
abbrev Root := Nat
/-- Source roots on this path only, innermost first. -/
abbrev Stack := List Root

/-- A branch may use each source root at most once. -/
def enter (s : Stack) (r : Root) : Bool := decide (r ∉ s)

/-- Nested replay also checks for a strict decrease in evidence nodes. -/
def descend (s : Stack) (r : Root) (parent child : Nat) : Bool :=
  enter s r && decide (child < parent)

/-- The root guard considered independently of evidence. -/
def walk : Stack → List Root → Bool
  | _, [] => true
  | s, r :: rs => enter s r && walk (r :: s) rs

/-- The root guard recognises exactly simple paths. -/
theorem walk_iff (s rs : Stack) (simple : s.Nodup) :
    walk s rs = true ↔ (rs.reverse ++ s).Nodup := by
  induction rs generalizing s with
  | nil => simp [walk, simple]
  | cons r rs ih =>
    rw [walk, Bool.and_eq_true, List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · rintro ⟨guard, rest⟩
      exact (ih _ (List.nodup_cons.mpr ⟨of_decide_eq_true guard, simple⟩)).mp rest
    · intro unique
      have clean : (r :: s).Nodup := (List.nodup_append.mp unique).2.1
      exact ⟨decide_eq_true (List.nodup_cons.mp clean).1, (ih _ clean).mpr unique⟩

theorem no_circular_proof (rs : Stack) (ok : walk [] rs = true) : rs.Nodup := by
  have h := (walk_iff [] rs (by simp)).mp ok
  simp only [List.append_nil] at h
  exact h.perm (List.reverse_perm rs)

/-- A proper subtree, such as the witness attachment of an inline source act. -/
inductive Inline : SExpr → SExpr → Prop
  | direct {x : SExpr} {xs : List SExpr} : x ∈ xs → Inline x (.list xs)
  | nested {x y : SExpr} {xs : List SExpr} : x ∈ xs → Inline y x → Inline y (.list xs)

theorem child_lt {x : SExpr} {xs : List SExpr} (mem : x ∈ xs) :
    x.size < (SExpr.list xs).size := by
  have bound (ys : List SExpr) (n : Nat) :
      let total := ys.foldl (fun acc e => acc + e.size) n
      n ≤ total ∧ ∀ y ∈ ys, y.size ≤ total := by
    induction ys generalizing n with
    | nil => simp
    | cons z zs ih =>
      simp only [List.foldl_cons, List.mem_cons]
      obtain ⟨lower, members⟩ := ih (n + z.size)
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) lower, ?_⟩
      rintro y (rfl | inTail)
      · exact Nat.le_trans (Nat.le_add_left _ _) lower
      · exact members y inTail
  have le := (bound xs 0).2 x mem
  rw [SExpr.size]
  omega

theorem inline_lt {child parent : SExpr} (sub : Inline child parent) :
    child.size < parent.size := by
  induction sub with
  | direct mem => exact child_lt mem
  | nested mem _ ih => exact Nat.lt_trans ih (child_lt mem)

/-- Local steps decrease the admission index. A nested call decreases the
number of evidence nodes and may restart at any local index. -/
inductive Needs : (Stack × SExpr × Nat) → (Stack × SExpr × Nat) → Prop
  | earlier {s : Stack} {p : SExpr} {i j : Nat} : i < j → Needs (s,p,i) (s,p,j)
  | source {s : Stack} {r : Root} {p c : SExpr} {i j : Nat} :
      descend s r p.size c.size = true → Needs (r :: s,c,i) (s,p,j)

theorem accessible (s : Stack) (p : SExpr) (i : Nat) : Acc Needs (s,p,i) := by
  generalize eq : p.size = k
  induction k using Nat.strongRecOn generalizing s p i with
  | ind k outer =>
    induction i using Nat.strongRecOn with
    | ind i inner =>
      apply Acc.intro
      intro child h
      cases h with
      | earlier lt => exact inner _ lt
      | source guard =>
        rw [descend, Bool.and_eq_true] at guard
        have lt := of_decide_eq_true guard.2
        rw [eq] at lt
        exact outer _ lt _ _ _ rfl

theorem well_founded_verification : WellFounded Needs :=
  ⟨fun ⟨s, p, i⟩ => accessible s p i⟩

/-- Decoded source selection. For a dynamic selector 'root' is read from
the authenticated act, with an additional authority required by policy. -/
structure Selection where
  /-- Canonical source dialect identity. -/
  dialect : Nat
  /-- Address of the entire sealed nomination. -/
  root : Root
  /-- A dynamic selector requires a trusted signer. -/
  authority : Option Nat

/-- Inputs obtained by authenticating and replaying the supplied evidence. -/
structure Transcript where
  /-- Canonical source dialect identity. -/
  dialect : Nat
  /-- Address of the entire sealed nomination. -/
  root : Root
  /-- Authenticated signer of the source nomination. -/
  opener : Nat
  /-- Envelope and signature checks. -/
  authentic : Bool
  /-- Ordinary source admission, including nested calls. -/
  admitted : VerificationResult
  /-- Typed query evaluated after successful replay. -/
  holds : Bool

/-- Check the exact dialect, root, optional opener and envelope integrity. -/
def matchesSource (q : Selection) (t : Transcript) : Prop :=
  t.dialect = q.dialect ∧ t.root = q.root ∧
  (q.authority = none ∨ q.authority = some t.opener) ∧ t.authentic = true

instance (q : Selection) (t : Transcript) : Decidable (matchesSource q t) := by
  unfold matchesSource
  infer_instance

/-- Only a successfully admitted cut can establish a query. -/
def verify (s : Stack) (q : Selection) (e : Option Transcript) : VerificationResult :=
  if enter s q.root then
    match e with
    | none => unknown
    | some t =>
      if matchesSource q t then
        match t.admitted with
        | valid => if t.holds then valid else violation
        | other => other
      else violation
  else violation

theorem valid_iff (s : Stack) (q : Selection) (e : Option Transcript) :
    verify s q e = valid ↔
      q.root ∉ s ∧
      ∃ t, e = some t ∧ matchesSource q t ∧ t.admitted = valid ∧ t.holds = true := by
  cases e with
  | none => simp [verify, enter]; split <;> simp
  | some t =>
    by_cases guard : q.root ∉ s
    · cases h : t.admitted <;> simp [verify, enter, guard, h] <;> split <;> simp_all
    · simp [verify, enter, guard]

theorem repeated_root (s : Stack) (q : Selection) (e : Option Transcript)
    (again : q.root ∈ s) : verify s q e = violation := by
  simp [verify,enter,again]

theorem wrong_opener (s : Stack) (q : Selection) (t : Transcript) (k : Nat)
    (bound : q.authority = some k) (wrong : k ≠ t.opener) :
    verify s q (some t) = violation := by
  simp [verify, matchesSource, bound, wrong]

/-- A successful call on an inline attachment yields a smaller dependency
at every local index, with no global clock or fixed bound on source depth. -/
theorem valid_dependency {s : Stack} {q : Selection} {e : Option Transcript}
    {parent child : SExpr} (sub : Inline child parent)
    (ok : verify s q e = valid) (i j : Nat) :
    Needs (q.root :: s,child,i) (s,parent,j) := by
  have fresh := (valid_iff s q e).mp ok |>.1
  apply Needs.source
  simp [descend, enter, fresh, inline_lt sub]

theorem missing_source {s : Stack} {q : Selection} (can : enter s q.root = true) :
    verify s q none = unknown := by simp [verify, can]

/-- The same authenticated input and outcomes give the same verdict even
when the same ancestor roots occur in a different order. -/
theorem agreement {s t : Stack} (same : s.Perm t) (q : Selection) (e : Option Transcript) :
    verify s q e = verify t q e := by
  simp only [verify, enter, same.mem_iff]

end CBCL.ThreadWitness
