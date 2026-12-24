import LeanCbcl.WitnessFrom

/-!
# Pinned, metered language execution

One transition consumes one fuel unit. A charged interpreter block expands
to that many transitions, with its observable effect at the end. This is a
model of the host contract. The VM, cost instrumentation, codec, digest
binding and authentication of the actual bytes remain trust boundaries.
-/
set_option autoImplicit false
namespace CBCL.Witness.Budget
open VerificationResult
variable {α β γ : Type}

/-- One total, deterministic charged transition. Traps finish with violation. -/
abbrev Machine (α : Type) := α → Sum VerificationResult α

/-- Fuel bounds the host even when the guest never reaches a return. -/
def run (step : Machine α) : Nat → α → Option VerificationResult
  | 0, _ => none
  | n+1, s => match step s with
    | .inl v => some v
    | .inr t => run step n t

/-- Independent, unmetered semantics for finite computations. -/
inductive Finishes (step : Machine α) : α → Nat → VerificationResult → Prop
  | done {s v} (h : step s = .inl v) : Finishes step s 1 v
  | more {s t n v} (h : step s = .inr t) (rest : Finishes step t n v) :
      Finishes step s (n+1) v

theorem sound {step : Machine α} {fuel : Nat} {s : α} {v : VerificationResult}
    (ok : run step fuel s = some v) : ∃ n ≤ fuel, Finishes step s n v := by
  induction fuel generalizing s with
  | zero => simp [run] at ok
  | succ f ih =>
    cases h : step s with
    | inl result =>
      simp [run,h] at ok
      subst result
      exact ⟨1, Nat.succ_pos f, .done h⟩
    | inr t =>
      simp [run,h] at ok
      obtain ⟨n,le,p⟩ := ih ok
      exact ⟨n+1, Nat.succ_le_succ le, .more h p⟩

theorem complete {step : Machine α} {n fuel : Nat} {s : α} {v : VerificationResult}
    (p : Finishes step s n v) (enough : n ≤ fuel) : run step fuel s = some v := by
  induction p generalizing fuel with
  | done h => cases fuel with
    | zero => omega
    | succ => simp [run,h]
  | more h _ ih => cases fuel with
    | zero => omega
    | succ => simp [run,h,ih (Nat.le_of_succ_le_succ enough)]

theorem run_iff (step : Machine α) (s : α) (fuel : Nat) (v : VerificationResult) :
    run step fuel s = some v ↔ ∃ n ≤ fuel, Finishes step s n v :=
  ⟨sound, fun ⟨_,le,p⟩ => complete p le⟩

theorem exhausted_iff (step : Machine α) (s : α) (fuel : Nat) :
    run step fuel s = none ↔ ∀ v n, n ≤ fuel → ¬ Finishes step s n v := by
  constructor
  · intro exhausted v n le p
    have ok := complete p le
    simp [exhausted] at ok
  · intro absent
    cases h : run step fuel s with
    | none => rfl
    | some v =>
      obtain ⟨n,le,p⟩ := sound h
      exact False.elim (absent v n le p)

theorem infinite_loop (s : α) (fuel : Nat) :
    run (fun t => .inr t) fuel s = none := by
  induction fuel <;> simp_all [run]

/-- Two interpreters may use different concrete states. They implement the
same charged transition system when related states return the same answer
or both take a step to related states. -/
def Simulates (a : Machine α) (b : Machine β) (rel : α → β → Prop) : Prop :=
  ∀ x y, rel x y → match a x, b y with
    | .inl v, .inl w => v = w
    | .inr s, .inr t => rel s t
    | _, _ => False

theorem agreement {a : Machine α} {b : Machine β} {rel : α → β → Prop}
    (sim : Simulates a b rel) {x : α} {y : β} (same : rel x y) (fuel : Nat) :
    run a fuel x = run b fuel y := by
  induction fuel generalizing x y with
  | zero => rfl
  | succ n ih =>
    have step := sim x y same
    cases ha : a x <;> cases hb : b y <;> simp [ha,hb] at step
    · simp [run,ha,hb,step]
    · simp [run,ha,hb,ih step]

/-- The signed header contains the module/profile digest and per-call limit. -/
structure Header where
  /-- Canonical digest of the runtime profile and guest bytes. -/
  pin : String
  /-- Positive allowance for each entry point, within the profile limit. -/
  fuel : Nat

/-- No lookup by name alone. A local inability to run is represented by none. -/
def select (h : Header) (installed : Option String) (step : Machine α) (s : α) :
    VerificationResult :=
  if installed = some h.pin then (run step h.fuel s).getD violation else unknown

theorem unavailable (h : Header) (installed : Option String) (step : Machine α) (s : α)
    (missing : installed ≠ some h.pin) : select h installed step s = unknown := by
  simp [select,missing]

theorem pinned_agreement (h : Header) {a : Machine α} {b : Machine β} {rel : α → β → Prop}
    (sim : Simulates a b rel) {x : α} {y : β} (same : rel x y) :
    select h (some h.pin) a x = select h (some h.pin) b y := by
  simp [select,agreement sim same]

theorem valid_iff (h : Header) (installed : Option String) (step : Machine α) (s : α) :
    select h installed step s = valid ↔
    installed = some h.pin ∧ ∃ n ≤ h.fuel, Finishes step s n valid := by
  by_cases eq : installed = some h.pin
  · rw [← run_iff]
    cases r : run step h.fuel s <;> simp [select,eq,r]
  · simp [select,eq]

/-- Exact debiting of signed allowances. This includes skipped and missing
inputs. A validation pass and each expanded witness scope start afresh. -/
def reserve : Nat → List Nat → Option Nat
  | budget, [] => some budget
  | budget, n :: ns => if n ≤ budget then reserve (budget - n) ns else none

theorem reserve_iff (budget left : Nat) (ns : List Nat) :
    reserve budget ns = some left ↔ ns.sum + left = budget := by
  induction ns generalizing budget with
  | nil => simp [reserve,eq_comm]
  | cons n ns ih =>
    by_cases le : n ≤ budget
    · simp only [reserve,if_pos le,ih,List.sum_cons]
      omega
    · simp [reserve,le]
      omega

/-- Successful admission of this language leaf requires complete typed
inputs, the exact installed pin and a finite computation within the limit. -/
theorem dispatch_iff (xs : From.Rows γ) (h : Header) (installed : Option String)
    (step : Machine α) (start : From.Inputs γ → α) :
    From.dispatch xs (fun vs => select h installed step (start vs)) = valid ↔
    ∃ vs, xs.mapM From.value = some vs ∧ installed = some h.pin ∧
      ∃ n ≤ h.fuel, Finishes step (start vs) n valid := by
  simp only [From.valid_iff,valid_iff]

/-- Installed validators must return valid. A missing validator holds the
whole dialect pending, including a goal under an unselected alternative. -/
def validate (h : Header) (installed : Option String) (step : Machine α)
    (s : α) : VerificationResult :=
  if installed = some h.pin then
    if run step h.fuel s = some valid then valid else violation
  else unknown

theorem validate_iff (h : Header) (installed : Option String) (step : Machine α) (s : α) :
    validate h installed step s = valid ↔
    installed = some h.pin ∧ ∃ n ≤ h.fuel, Finishes step s n valid := by
  rw [← run_iff]
  unfold validate
  split <;> simp_all

/-- One language obligation, with fresh fuel for validation and execution.
Both phases use the same installed module and signed allowance. -/
theorem checked_iff (h : Header) (installed : Option String) (step : Machine α)
    (initial : α) (xs : From.Rows γ) (start : From.Inputs γ → α) :
    meet (validate h installed step initial)
      (From.dispatch xs (fun vs => select h installed step (start vs))) = valid ↔
    installed = some h.pin ∧ (∃ n ≤ h.fuel, Finishes step initial n valid) ∧
      ∃ vs, xs.mapM From.value = some vs ∧
        ∃ n ≤ h.fuel, Finishes step (start vs) n valid := by
  rw [meet_valid,validate_iff,dispatch_iff]
  by_cases pin : installed = some h.pin <;> simp [pin,and_assoc]

theorem replay {s t : From.Cuts γ} (grows : From.Grows s t)
    (bs : List (String × From.Selector γ)) (h : Header) (step : Machine α)
    (start : From.Inputs γ → α)
    (done : From.dispatch (From.rows s bs)
      (fun vs => select h (some h.pin) step (start vs)) ≠ unknown) :
    From.dispatch (From.rows t bs) (fun vs => select h (some h.pin) step (start vs)) =
    From.dispatch (From.rows s bs) (fun vs => select h (some h.pin) step (start vs)) :=
  From.replay grows bs _ done

/-- Agreement lifts to every grounded admission decision, including all
inputs of an expanding role check. -/
theorem admission_agreement {a : Machine α} {b : Machine β} {rel : α → β → Prop}
    (sim : Simulates a b rel) (h : Header) (left : From.Inputs γ → α)
    (right : From.Inputs γ → β) (same : ∀ vs, rel (left vs) (right vs))
    (xs : List (From.Rows γ)) :
    xs.map (fun rows => From.dispatch rows (fun vs => select h (some h.pin) a (left vs))) =
    xs.map (fun rows => From.dispatch rows (fun vs => select h (some h.pin) b (right vs))) := by
  have eq : (fun vs => select h (some h.pin) a (left vs)) =
      (fun vs => select h (some h.pin) b (right vs)) :=
    funext fun vs => pinned_agreement h sim (same vs)
  rw [eq]

end CBCL.Witness.Budget
