import Spindle.Modal.Reason
import LeanCbcl.WitnessEntries

/-! Link the actual Spindle modal calculus with CBCL's native verdict proof.
Build using scripts/check-spindle-bridge.sh, which checks the upstream revision.
The input boundary is a grounded, single-head modal theory. -/
set_option autoImplicit false
namespace SpindleBridge
open Spindle.Modal CBCL.Witness.Language CBCL.VerificationResult

def positive : ConclusionType → Bool
  | .definitelyProvable | .defeasiblyProvable => true
  | _ => false

def classify (goal : Lit) (entry : ConclusionType × Lit) : Observation :=
  if entry.2.normalize = goal.normalize then
    match entry.1 with
    | .definitelyProvable => .strict
    | .defeasiblyProvable => .defeasible
    | .defeasiblyNotProvable => .refuted
    | .definitelyNotProvable => .irrelevant
  else if positive entry.1 && opposes goal entry.2 then .opposed else .irrelevant

def evaluate (goal : Lit) (s : State) : CBCL.VerificationResult :=
  native ((s.map (classify goal)).foldl scan 0)

-- State the condition directly in terms of the upstream tagged conclusions.
def Supports (s : State) (g : Lit) : Prop :=
  (∃ c ∈ s, c.2.normalize = g.normalize ∧ positive c.1 = true) ∧
  (¬ ∃ c ∈ s, c.2.normalize = g.normalize ∧ c.1 = .defeasiblyNotProvable) ∧
  (¬ ∃ c ∈ s, c.2.normalize ≠ g.normalize ∧ positive c.1 = true ∧ opposes g c.2 = true)

private theorem obs (g : Lit) (c : ConclusionType × Lit) :
    ((classify g c = .strict ∨ classify g c = .defeasible) ↔
      c.2.normalize = g.normalize ∧ positive c.1 = true) ∧
    (classify g c = .refuted ↔ c.2.normalize = g.normalize ∧ c.1 = .defeasiblyNotProvable) ∧
    (classify g c = .opposed ↔ c.2.normalize ≠ g.normalize ∧
      positive c.1 = true ∧ opposes g c.2 = true) := by
  rcases c with ⟨tag,l⟩
  cases tag <;> by_cases eq : l.normalize = g.normalize <;> cases h : opposes g l <;>
    simp [classify, positive, eq, h]

theorem supported_iff (s : State) (g : Lit) : evaluate g s = valid ↔ Supports s g := by
  rw [evaluate, rust_verdict_eq, verdict_iff]
  simp only [Permitted, List.mem_map, Supports]
  have h := obs g
  grind

/-- Universal composition on the completed closure of every ground theory. -/
theorem modal_admission (t : MTheory) (g : Lit) :
    step t.normalize (reason t) = reason t ∧
      (evaluate g (reason t) = valid ↔ Supports (reason t) g) :=
  ⟨close_fixedpoint t.normalize, supported_iff _ _⟩

-- A grounder maps the checked values to a theory and goal. The upstream
-- calculus supplies the conclusion stream used by the adapter's verdict.
open CBCL.Witness.Spindle in
theorem typed_modal_admission (ctx : Context) (slots : List Slot)
    (theory : List Value → MTheory) (query : List Value → Lit) :
    check ctx slots (fun vs => (reason (theory vs)).map (classify (query vs))) = valid ↔
      ∃ vs, List.Forall₂ (Supplies ctx) slots vs ∧
        Supports (reason (theory vs)) (query vs) := by
  rw [check_iff]
  apply exists_congr
  intro vs
  apply and_congr_right'
  rw [← supported_iff, evaluate, rust_verdict_eq, verdict_iff]

-- A successful modal verdict entails both preflight and actual support.
-- Passing preflight never replaces the upstream proof obligation.
open CBCL.Witness.Spindle CBCL.Witness.Entries in
theorem checked_modal_admission (d : Definition) (ctx : Context) (slots : List Slot)
    (theory : List Value → MTheory) (query : List Value → Lit) (ok : Conforms d ctx) :
    call .verify (ctx, slots, fun vs => (reason (theory vs)).map (classify (query vs))) = valid ↔
      call .check (d, slots) = true ∧
      ∃ vs, List.Forall₂ (Supplies ctx) slots vs ∧
        Supports (reason (theory vs)) (query vs) := by
  rw [← typed_modal_admission]
  exact ⟨fun v => ⟨valid_requires_check d ctx slots _ ok v, v⟩, fun h => h.2⟩

def profile : List (String × RuleType) :=
  [("always", .strict), ("normally", .defeasible), ("except", .defeater)]

def goal : Lit := { atom := "mint(@alice)", mode := .permission }
def frozen : Lit := { atom := "suspended(@alice)" }
def certified : Lit := { atom := "accredited(@alice)" }
def document : Lit := { atom := "document(@alice)" }

def scenario (grant ban : RuleType) (priority : Nat) (issued suspended : Bool) : MTheory where
  rules := [
    ⟨"recognise", .strict, [document], certified⟩,
    ⟨"grant", grant, [certified], goal⟩,
    ⟨"ban", ban, [frozen], { goal with mode := .forbidden }⟩] ++
    (if issued then [⟨"doc",.fact,[],document⟩] else []) ++
    (if suspended then [⟨"freeze",.fact,[],frozen⟩] else [])
  priority := if priority = 1 then [("grant","ban")]
              else if priority = 2 then [("ban","grant")] else []

def showResult : CBCL.VerificationResult → String
  | .unknown => "pending"
  | .violation => "rejected"
  | .valid => "accepted"

def casesForRust : IO Unit := do
  for (a,grant) in profile do
    for (b,ban) in profile do
      for p in [0,1,2] do
        for issued in [true,false] do
          for suspended in [true,false] do
            let t := scenario grant ban p issued suspended
            IO.println (String.intercalate " " [a, b, toString p, toString issued,
              toString suspended, showResult (evaluate goal (reason t))])

end SpindleBridge

def main : IO Unit := SpindleBridge.casesForRust
