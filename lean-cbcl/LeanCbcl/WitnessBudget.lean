import LeanCbcl.Witness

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

/-- The pinned package fixes both its identity and its per-call limit. -/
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

end CBCL.Witness.Budget
