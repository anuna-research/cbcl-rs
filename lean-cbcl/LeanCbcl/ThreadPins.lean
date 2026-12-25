import LeanCbcl.Threads

/-!
# Resolving a source dialect before signing

The registry has already been filtered by the requested name. Each computed
pin is the hash of the installed signable definition. Parsing, digest
computation and authentication of the source root are boundary assumptions.
-/
set_option autoImplicit false
namespace CBCL.Threads.Pins
open VerificationResult

/-- A matching definition and the hash recorded at installation. -/
structure Entry where
  /-- Recorded installation hash, possibly absent or unverified. -/
  claimed : Option String
  /-- Independently recomputed full dialect hash. -/
  computed : String

/-- Use the first pin only when every matching definition checks and agrees. -/
def resolve : List Entry → Option String
  | [] => none
  | e :: es =>
    if (e :: es).all (fun x => x.claimed == some e.computed && x.computed == e.computed)
    then some e.computed else none

/-- A name must denote exactly one verified pin, even with duplicate entries. -/
theorem resolve_iff (es : List Entry) (p : String) :
    resolve es = some p ↔ es ≠ [] ∧ ∀ e ∈ es, e.claimed = some p ∧ e.computed = p := by
  cases es with
  | nil => simp [resolve]
  | cons e es =>
    rw [resolve]
    constructor
    · split
      next ok =>
        intro eq
        cases eq
        exact ⟨by simp, by simpa only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] using ok⟩
      next => simp
    · rintro ⟨_, all⟩
      have first := (all e (by simp)).2
      rw [if_pos]
      · rw [first]
      · simpa only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, first] using all

/-- Reordering the available definitions cannot select a different pin. -/
theorem order_independent {xs ys : List Entry} (h : xs.Perm ys) :
    resolve xs = resolve ys := by
  have same (p : String) : resolve xs = some p ↔ resolve ys = some p := by
    simp only [resolve_iff, Ne, ← List.length_eq_zero_iff, h.length_eq, h.mem_iff]
  cases hx : resolve xs with
  | some p => exact ((same p).mp hx).symm
  | none =>
    cases hy : resolve ys with
    | none => rfl
    | some p => exact hx.symm.trans ((same p).mpr hy)

/-- A literal has already passed the canonical multihash syntax check. -/
inductive Target where
  | literal (pin : String)
  | named (name : String)

/-- Elaborate a single declaration row into the two signed symbols. -/
def row (env : String → List Entry) (key : String) (target : Target) : Option SExpr := do
  let pin ← match target with
    | .literal p => some p
    | .named n => resolve (env n)
  return .list [.atom (.symbol key), .atom (.symbol pin)]

/-- The name and literal produce the same signed row in any receiving registry. -/
theorem portable (env other : String → List Entry) (key name pin : String)
    (ok : resolve (env name) = some pin) :
    row env key (.named name) = row other key (.literal pin) := by
  simp [row, ok]

/-- Local thread edge check after authentication. Only a missing root can wait. -/
def check (pin : String) : Option String → VerificationResult
  | none => unknown
  | some actual => if actual = pin then valid else violation

/-- This edge can pass only with the authenticated source of the pinned type. -/
theorem valid_iff (pin : String) (actual : Option String) :
    check pin actual = valid ↔ actual = some pin := by
  cases actual <;> simp [check]

/-- A valid edge enforces agreement with every definition used at signing. -/
theorem replay (es : List Entry) (pin : String) (actual : Option String)
    (ok : resolve es = some pin) (accepted : check pin actual = valid) :
    ∀ e ∈ es, e.claimed = actual ∧ actual = some e.computed := by
  intro e he
  obtain ⟨claim, computed⟩ := (resolve_iff es pin |>.mp ok).2 e he
  rw [(valid_iff pin actual).mp accepted, claim, computed]
  exact ⟨rfl, rfl⟩

end CBCL.Threads.Pins
