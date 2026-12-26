import LeanCbcl.WitnessGate

/-!
# Signed witness expressions

Source groups are nonempty. Preparation checks the complete attachment before
evaluation, even under disjunction. A leaf closes over the authenticated context,
its own signed language policy and the evidence supplied at its position.
-/
set_option autoImplicit false
namespace CBCL.Witness.Composition
open VerificationResult

variable {M : Type}

/-- Heads recognised by CBCL outside an opaque language call. -/
inductive Op where
  | conj
  | disj
  deriving DecidableEq, Repr

/-- Neutral accumulator for the Rust loop. -/
def start : Op → VerificationResult
  | .conj => valid
  | .disj => violation

/-- A terminal result which cannot be changed by later operands. -/
def stop : Op → VerificationResult
  | .conj => violation
  | .disj => valid

/-- Truth-order operations, distinct from the information order used by replay. -/
def combine : Op → VerificationResult → VerificationResult → VerificationResult
  | .conj => meet
  | .disj => join

/-- Interpret a prepared group in the same algebra as admission and quorum. -/
def group (op : Op) (rs : List (Rule M)) : Rule M :=
  rs.foldr (match op with | .conj => Rule.both | .disj => Rule.either) (.atom (start op))

theorem and_valid (s : Store M) (rs : List (Rule M)) :
    eval s (group .conj rs) = valid ↔ ∀ r ∈ rs, Satisfied s r := by
  rw [valid_iff]
  induction rs with
  | nil => simp [group, start, Satisfied]
  | cons r rs ih =>
    simp [group] at ih
    simp [group, Satisfied, ih]

theorem or_valid (s : Store M) (rs : List (Rule M)) :
    eval s (group .disj rs) = valid ↔ ∃ r ∈ rs, Satisfied s r := by
  rw [valid_iff]
  induction rs with
  | nil => simp [group, start, Satisfied]
  | cons r rs ih =>
    simp [group] at ih
    simp [group, Satisfied, ih]

/-- A single failed conjunct refutes the group, even with missing modules. -/
theorem and_invalid (s : Store M) (rs : List (Rule M)) :
    eval s (group .conj rs) = violation ↔ ∃ r ∈ rs, eval s r = violation := by
  have fail (a b : VerificationResult) :
      meet a b = violation ↔ a = violation ∨ b = violation := by
    cases a <;> cases b <;> decide
  induction rs with
  | nil => simp [group, start, eval]
  | cons r rs ih =>
    simp [group] at ih
    simp [group, eval, fail, ih]

/-- A disjunction fails only when every alternative fails. -/
theorem or_invalid (s : Store M) (rs : List (Rule M)) :
    eval s (group .disj rs) = violation ↔ ∀ r ∈ rs, eval s r = violation := by
  have fail (a b : VerificationResult) :
      join a b = violation ↔ a = violation ∧ b = violation := by
    cases a <;> cases b <;> decide
  induction rs with
  | nil => simp [group, start, eval]
  | cons r rs ih =>
    simp [group] at ih
    simp [group, eval, fail, ih]

/-- The loop keeps its accumulator on neutral inputs, remembers unknown and
returns immediately on the first decisive child. -/
def scan (op : Op) : VerificationResult → List VerificationResult → VerificationResult
  | acc, [] => acc
  | acc, x :: xs => if x = stop op then stop op
                    else scan op (if x = unknown then unknown else acc) xs

private theorem scan_aux (op : Op) (vs : List VerificationResult)
    (acc : VerificationResult) (live : acc ≠ stop op) :
    scan op acc vs = combine op acc (vs.foldr (combine op) (start op)) := by
  induction vs generalizing acc with
  | nil => cases op <;> cases acc <;> rfl
  | cons x xs ih =>
    rw [scan, List.foldr_cons]
    split
    · subst x; cases op <;> cases acc <;> rfl
    · rw [ih (if x = unknown then unknown else acc) (by split; cases op <;> decide; exact live)]
      generalize xs.foldr (combine op) (start op) = tail
      cases op <;> cases x <;> cases acc <;> cases tail <;> simp_all [combine, stop, meet, join]

/-- Agreement for arbitrary arity, including unknown before a decisive child. -/
theorem scan_eq (op : Op) (s : Store M) (rs : List (Rule M)) :
    scan op (start op) (rs.map (eval s)) = eval s (group op rs) := by
  rw [scan_aux _ _ _ (by cases op <;> decide)]
  have neutral (x : VerificationResult) : combine op (start op) x = x := by
    cases op <;> cases x <;> rfl
  rw [neutral]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    cases op <;> rfl

/-- A call already contains the target context and signed policy, never a
sibling's evidence. -/
inductive Expr (M : Type) where
  | call (pin : String) (run : SExpr → M → VerificationResult)
  | branch (op : Op) (children : List (Expr M))

/-- Shape validation takes place outside the verdict algebra. A malformed child
is a preparation failure even if a sibling could establish a disjunction. -/
def prepare : Expr M → SExpr → Option (Rule M)
  | .call pin run, data => some (.verify pin (run data))
  | .branch op children, .list values => do
    guard (!children.isEmpty && children.length == values.length)
    let readers := children.map fun child => prepare child
    let rules ← (readers.zip values).mapM fun (read, value) => read value
    return group op rules
  | .branch _ _, .atom _ => none

/-- No result from any verifier can override a structurally invalid attachment. -/
def run (s : Store M) (expr : Expr M) (data : SExpr) : VerificationResult :=
  ((prepare expr data).map (eval s)).getD violation

theorem run_valid (s : Store M) (expr : Expr M) (data : SExpr) :
    run s expr data = valid ↔ ∃ r, prepare expr data = some r ∧ Satisfied s r := by
  cases h : prepare expr data <;> simp [run, h, valid_iff]

theorem wrong_arity (s : Store M) (op : Op) (children : List (Expr M)) (values : List SExpr)
    (bad : children.length ≠ values.length) :
    run s (.branch op children) (.list values) = violation := by
  simp [run, prepare, bad, guard]
  rfl

/-- Participants replaying the same signed request need agree only on the
packages it mentions. The rest of either participant's store is irrelevant. -/
theorem participant_agreement {s t : Store M} (expr : Expr M) (data : SExpr)
    (agree : ∀ r, prepare expr data = some r → ∀ pin, Mentions pin r → s pin = t pin) :
    run s expr data = run t expr data := by
  cases h : prepare expr data with
  | none => simp [run, h]
  | some r =>
    simp only [run, h, Option.map_some, Option.getD_some]
    exact local_agreement r (agree r h)

/-- Adding a missing package cannot change either terminal answer. -/
theorem stable {s t : Store M} (grows : Extends s t) (expr : Expr M) (data : SExpr)
    (done : run s expr data ≠ unknown) : run t expr data = run s expr data := by
  cases h : prepare expr data with
  | none => simp [run, h]
  | some r =>
    simp [run, h] at done ⊢
    exact terminal_stable grows r done

end CBCL.Witness.Composition
