import LeanCbcl.WitnessGate
import LeanCbcl.WitnessAdmission

/-!
# Refinement of the previous combined evaluator

A prepared reference request carries two grounded rules. For an inapplicable
scope the rule is the constant valid. Profile validation and source replay
can contribute conjuncts. The grounding and host authentication assumptions
are the same as in Witness.lean.
-/
set_option autoImplicit false
namespace CBCL.WitnessBoundary
open VerificationResult Witness WitnessGate
variable {α : Type}

/-- Opaque to core. The reference interpreter can inspect both scopes. -/
abbrev Scopes (α : Type) := Witness.Rule α × Witness.Rule α

/-- Interpret the scoped program entirely behind the protocol boundary. -/
def reference (s : Store α) : Interpreter (Scopes α) :=
  fun r => some (eval s (.both r.1 r.2))

/-- The reference implementation reproduces the previous in-line check
for all three results, without an assumption that the result is final. -/
theorem equivalent (v : VerificationResult) (s : Store α) (cast act : Witness.Rule α) :
    admit v (reference s) (.guarded (cast,act)) =
      meet v (meet (eval s cast) (eval s act)) := by
  rfl

/-- The interpreter preserves both obligations and the ordinary gate. -/
theorem accepted_iff (v : VerificationResult) (s : Store α) (cast act : Witness.Rule α) :
    admit v (reference s) (.guarded (cast,act)) = valid ↔
      v = valid ∧ Satisfied s cast ∧ Satisfied s act := by
  rw [equivalent, admission_iff]

/-- Discharge the abstract stability premise for actual witness stores,
including missing referenced evidence delivered later. -/
theorem reference_stable {s t : Store α} (grows : Extends s t)
    (v : VerificationResult) (p : Prepared (Scopes α))
    (done : admit v (reference s) p ≠ unknown) :
    admit v (reference t) p = admit v (reference s) p := by
  apply stable _ done
  cases p with
  | plain | malformed => exact kle_refl _
  | guarded pair => exact replay_mono grows (.both pair.1 pair.2)

/-- A different backend is substitutable exactly when it agrees on both
positive and negative judgements. Matching only successful acts would
leave a permanent refusal indistinguishable from a missing dependency. -/
theorem interchangeable_iff (s : Store α) (run : Interpreter (Scopes α)) :
    (∀ v p, admit v run p = admit v (reference s) p) ↔
    ∀ q, ((run q).getD unknown = valid ↔ Satisfied s (.both q.1 q.2)) ∧
         ((run q).getD unknown = violation ↔ Refuted s (.both q.1 q.2)) := by
  simp only [← valid_iff, ← invalid_iff]
  have identity (a : VerificationResult) : meet valid a = a := by cases a <;> rfl
  constructor
  · intro agrees q
    have h := agrees valid (.guarded q)
    simp only [admit, identity, dispatch, reference, Option.getD_some] at h
    rw [h]
    simp
  · intro h v p
    cases p with
    | plain | malformed => rfl
    | guarded q =>
      have hq := h q
      have eq : (run q).getD unknown = eval s (.both q.1 q.2) := by
        generalize (run q).getD unknown = x at *
        generalize eval s (.both q.1 q.2) = y at *
        cases x <;> cases y <;> simp_all
      exact congrArg (meet v) eq

/-- The split also preserves order- and duplicate-independent replay of
a complete list of prepared requests from consistent delivery logs. -/
theorem delivery_replay {l r : List (String × α)} (hl : Consistent l) (hr : Consistent r)
    (same : ∀ row, row ∈ l ↔ row ∈ r) (xs : List (VerificationResult × Prepared (Scopes α))) :
    xs.map (fun x => admit x.1 (reference (store l)) x.2) =
      xs.map (fun x => admit x.1 (reference (store r)) x.2) := by
  apply replay
  intro q
  exact delivery_independent hl hr same (.both q.1 q.2)

end CBCL.WitnessBoundary
