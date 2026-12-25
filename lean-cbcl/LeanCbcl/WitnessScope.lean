import LeanCbcl.WitnessBudget

/-!
# Named witness checks and adapter work bounds

Names resolve in the signed dialect. The installed code is selected separately.
The cost statements concern charged transitions and the cardinality of grounding,
assuming faithful slot binding, a fixed ABI and the machine simulation in WitnessBudget.
-/
set_option autoImplicit false
namespace CBCL.Witness.Scoped
open VerificationResult Budget

variable {α : Type}

/-- A separate complexity argument can guarantee completion. A fuel limit alone
does not supply the cost function or the proof of a finite derivation. -/
theorem finishes_within {step : Machine α} {s : α} {v : VerificationResult}
    (cost : Nat → Nat) (size fuel : Nat)
    (bound : ∃ n ≤ cost size, Finishes step s n v)
    (fits : cost size ≤ fuel) : run step fuel s = some v := by
  obtain ⟨n,le,done⟩ := bound
  exact complete done (Nat.le_trans le fits)

/-- Checked multiplication of the nonempty choices for successive variables. -/
def multiply (limit : Nat) : Nat → List Nat → Option Nat
  | acc, [] => if acc ≤ limit then some acc else none
  | acc, w :: rest =>
    if acc * w ≤ limit then multiply limit (acc * w) rest else none

private theorem positive (ws : List Nat) (nz : 0 ∉ ws) : 1 ≤ ws.prod := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    simp only [List.mem_cons, not_or] at nz
    exact Nat.mul_pos (Nat.pos_of_ne_zero (Ne.symm nz.1)) (ih nz.2)

private theorem multiply_iff (ws : List Nat) (nz : 0 ∉ ws) (limit acc n : Nat) :
    multiply limit acc ws = some n ↔ n = acc * ws.prod ∧ n ≤ limit := by
  induction ws generalizing acc with
  | nil =>
    simp only [multiply, List.prod_nil, Nat.mul_one]
    split <;> simp_all <;> omega
  | cons w ws ih =>
    simp only [List.mem_cons, not_or] at nz
    simp only [multiply, List.prod_cons, ← Nat.mul_assoc]
    split
    · exact ih nz.2 _
    · have := Nat.le_mul_of_pos_right (acc * w) (positive ws nz.2)
      simp
      omega

/-- A later empty sort makes the Cartesian product empty even if earlier
widths would have exhausted the budget. No variables gives one instance. -/
def expansion (limit : Nat) (ws : List Nat) : Option Nat :=
  if 0 ∈ ws then some 0 else multiply limit 1 ws

/-- A successful reservation equals the exact Cartesian product. -/
theorem expansion_iff (limit n : Nat) (ws : List Nat) :
    expansion limit ws = some n ↔ n = ws.prod ∧ n ≤ limit := by
  unfold expansion
  split
  · rename_i h
    have zero : ws.prod = 0 := by
      induction ws with
      | nil => simp at h
      | cons w ws ih =>
        rcases List.mem_cons.mp h with rfl | tail
        · simp
        · simp [ih tail]
    simp [zero, eq_comm]
    omega
  · rename_i h
    simp only [multiply_iff ws h, Nat.one_mul]

/-- Reserve every rule or priority group before enumerating any of them. -/
def plan : Nat → List (List Nat) → Option Nat
  | limit, [] => some limit
  | limit, ws :: rest => do
    let size ← expansion limit ws
    plan (limit - size) rest

/-- The plan succeeds exactly when the total number of generated entries fits.
For Spindle the two runs use 256 rules and 2,048 priority pairs. -/
theorem plan_iff (groups : List (List Nat)) (limit left : Nat) :
    plan limit groups = some left ↔ (groups.map List.prod).sum + left = limit := by
  induction groups generalizing limit with
  | nil => simp [plan, eq_comm]
  | cons ws groups ih =>
    cases h : expansion limit ws with
    | none =>
      have lt : limit < ws.prod := by
        apply Nat.lt_of_not_ge
        intro no
        have ok := (expansion_iff limit ws.prod ws).mpr ⟨rfl, no⟩
        simp [h] at ok
      simp [plan, h]
      omega
    | some n =>
      obtain ⟨rfl, le⟩ := (expansion_iff limit n ws).mp h
      simp [plan, h, ih]
      omega

end CBCL.Witness.Scoped
