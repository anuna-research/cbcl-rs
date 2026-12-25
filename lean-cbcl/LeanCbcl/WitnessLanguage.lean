import LeanCbcl.WitnessQuorum

/-!
# Language-scoped witness obligations

The signed declaration fixes the theory and query. The adapter grounds the
query against the authenticated request and interprets the conclusion stream.
This file proves the CBCL boundary independently of SPL inference.
-/
set_option autoImplicit false
namespace CBCL.Witness.Language
open VerificationResult Quorum

/-- Projection of a completed Spindle engine conclusion onto a particular
normalized goal. An irrelevant literal or -D contributes no evidence. -/
inductive Observation where
  | strict
  | defeasible
  | refuted
  | opposed
  | irrelevant
  deriving DecidableEq, Repr

/-- Four independent bits, including inconsistent inputs. -/
structure Flags where
  /-- +D for the goal. -/
  strict : Bool
  /-- +d for the goal. -/
  defeasible : Bool
  /-- -d for the goal. -/
  refuted : Bool
  /-- A positively established opponent. -/
  opposed : Bool
  deriving DecidableEq

/-- Set semantics, independent of order and multiplicity. -/
def summary (xs : List Observation) : Flags :=
  ⟨decide (.strict ∈ xs), decide (.defeasible ∈ xs), decide (.refuted ∈ xs),
    decide (.opposed ∈ xs)⟩

/-- A constructive refutation or a proved opponent blocks admission. -/
def verdict (f : Flags) : VerificationResult :=
  if f.refuted || f.opposed then violation
  else if f.strict || f.defeasible then valid else unknown

/-- The signed goal has a positive proof and no disqualifying evidence. -/
def Permitted (xs : List Observation) : Prop :=
  (.strict ∈ xs ∨ .defeasible ∈ xs) ∧ .refuted ∉ xs ∧ .opposed ∉ xs

theorem verdict_iff (xs : List Observation) :
    verdict (summary xs) = valid ↔ Permitted xs := by
  simp [verdict, summary, Permitted]
  split <;> simp_all <;> grind

/-- The production table is read by both Lean and Rust. -/
def native (n : Nat) : VerificationResult :=
  match (include_str "../../crates/cbcl-spindle/src/decision.table").toList[n]? with
  | some 'V' => valid
  | some 'U' => unknown
  | _ => violation

/-- Encoding used for native dispatch. -/
def encode (f : Flags) : Nat :=
  f.strict.toNat + 2*f.defeasible.toNat + 4*f.refuted.toNat + 8*f.opposed.toNat

theorem table_eq (f : Flags) : native (encode f) = verdict f := by
  rcases f with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Native bit assignment for one normalized Spindle conclusion. -/
def mask : Observation → Nat
  | .strict => 1
  | .defeasible => 2
  | .refuted => 4
  | .opposed => 8
  | .irrelevant => 0

private theorem mask_cons (xs : List Observation) (x : Observation) :
    encode (summary (x::xs)) = mask x ||| encode (summary xs) := by
  cases x <;> simp [summary]
  all_goals
    cases (decide (Observation.strict ∈ xs)) <;>
      cases (decide (Observation.defeasible ∈ xs)) <;>
      cases (decide (Observation.refuted ∈ xs)) <;>
      cases (decide (Observation.opposed ∈ xs)) <;> decide

/-- Native flags accumulate in a single forward pass. -/
def scan (acc : Nat) (x : Observation) := acc ||| mask x

private theorem fold_mask (xs : List Observation) (n : Nat) :
    xs.foldl scan n = n ||| encode (summary xs) := by
  induction xs generalizing n with
  | nil => change n = n ||| 0; simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, mask_cons, scan, Nat.or_assoc]

/-- For every finite stream of classified engine conclusions, the Rust
loop and actual table give the declarative decision, including Unknown. -/
theorem rust_verdict_eq (xs : List Observation) :
    native (xs.foldl scan 0) = verdict (summary xs) := by
  rw [fold_mask, Nat.zero_or, table_eq]

theorem order_independent {xs ys : List Observation}
    (same : ∀ o, o ∈ xs ↔ o ∈ ys) :
    native (xs.foldl scan 0) = native (ys.foldl scan 0) := by
  simp only [rust_verdict_eq, summary, same]

end CBCL.Witness.Language
