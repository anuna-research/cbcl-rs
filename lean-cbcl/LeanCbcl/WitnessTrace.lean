import LeanCbcl.WitnessAdmission
import LeanCbcl.AdmissionStratification

/-!
# Regularity of witness-gated traces

This uses R6's abstract trace alphabet, with one State.Act per input letter.
One policy fixes the authenticated context, cast, inline evidence and pure
profiles. Grounding may inspect the current letter, never the trace prefix.
The verifier registry is fixed for one run. Giving a profile access to a changing
clock, a mutable registry or the running history violates this interface.
-/
set_option autoImplicit false
namespace CBCL.Witness

open VerificationResult R6DCFLPreservation
open State (Act)

/-- All inputs other than the causal automaton and immutable verifier registry
are fixed functions of a single authenticated act. -/
structure Policy (α : Type) where
  /-- Local ordinary checks, including authentication and shape. -/
  ordinary : Act → VerificationResult
  /-- Grounded obligation of the sealed cast, or the true rule. -/
  cast : Act → Rule α
  /-- Grounded obligation of this act, or the true rule. -/
  act : Act → Rule α

variable {α : Type}

/-- Local three-valued check before the separate causal test. -/
def verdict (p : Policy α) (s : Store α) (a : Act) : VerificationResult :=
  meet (p.ordinary a) (meet (eval s (p.cast a)) (eval s (p.act a)))

/-- Relevant verifier pins are determined without scanning any other act. -/
def referenced (p : Policy α) (a : Act) (pin : String) : Prop :=
  Mentions pin (p.cast a) ∨ Mentions pin (p.act a)

/-- Agreement on the referenced verifiers suffices for both scopes,
even when every other package is different. -/
theorem witnessLocality (p : Policy α) (a : Act) {s t : Store α}
    (agree : ∀ pin, referenced p a pin → s pin = t pin) :
    verdict p s a = verdict p t a := by
  unfold verdict
  rw [local_agreement (p.cast a) (fun k h => agree k (Or.inl h)),
      local_agreement (p.act a) (fun k h => agree k (Or.inr h))]

/-- Declarative local obligations are separate from the transition function. -/
def passes (p : Policy α) (s : Store α) (a : Act) : Prop :=
  p.ordinary a = valid ∧ Satisfied s (p.cast a) ∧ Satisfied s (p.act a)

/-- Unknown is never an accepting letter. -/
def ready (p : Policy α) (s : Store α) (a : Act) : Bool :=
  match verdict p s a with | valid => true | _ => false

/-- The decision bit implements the two declarative witness obligations. -/
theorem ready_iff (p : Policy α) (s : Store α) (a : Act) :
    ready p s a = true ↔ passes p s a := by
  have h : verdict p s a = valid ↔ passes p s a := admission_iff _ _ _ _
  rw [← h]
  unfold ready
  cases verdict p s a <;> decide

/-- Local evidence plus an independently specified R6 language of verbs. -/
def witnessed (p : Policy α) (s : Store α) (L : List String → Prop) (w : List Act) : Prop :=
  (∀ a ∈ w, passes p s a) ∧ L (w.map Act.verb)

/-- Readers can replay the same trace using different stores. -/
theorem witnessTraceLocality (p : Policy α) (w : List Act) (L : List String → Prop)
    {s t : Store α} (agree : ∀ a ∈ w, ∀ pin, referenced p a pin → s pin = t pin) :
    witnessed p s L w ↔ witnessed p t L w := by
  apply and_congr_left'
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  rw [← ready_iff, ← ready_iff]
  unfold ready
  rw [witnessLocality p a (agree a ha)]

/-- Product of one failure bit with the finite R6 carrier. -/
def gate {σ : Type} (ok : Act → Bool) (m : FinDFA String σ) : FinDFA Act (Bool × σ) where
  step b a := (b.1 && ok a, m.step b.2 a.verb)
  start := (true, m.start)
  accept b := b.1 && m.accept b.2
  states := [true,false].flatMap (fun b => m.states.map (Prod.mk b))
  start_mem := List.mem_flatMap.mpr
    ⟨true, by simp, List.mem_map.mpr ⟨m.start, m.start_mem, rfl⟩⟩
  closed := by
    intro b hb a
    obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr ⟨f && ok a, by cases f <;> cases ok a <;> simp,
      List.mem_map.mpr ⟨_, m.closed q hq a.verb, rfl⟩⟩

/-- Exact product simulation for arbitrary starting states and act words. -/
theorem gate_run {σ : Type} (ok : Act → Bool) (m : FinDFA String σ)
    (w : List Act) (b : Bool) (q : σ) :
    w.foldl (gate ok m).step (b,q) =
      (b && w.all ok, (w.map Act.verb).foldl m.step q) := by
  induction w generalizing b q with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons]
    change rest.foldl _ (b && ok a, m.step q a.verb) = _
    rw [ih]
    simp [Bool.and_assoc]

/-- The local gate preserves every regular protocol over the R6 name alphabet. -/
def gateRegular {σ : Type} {L : List String → Prop} (p : Policy α) (s : Store α)
    (reg : IsRegular String σ L) :
    IsRegular Act (Bool × σ) (witnessed p s L) := by
  have correct : ∀ w, (gate (ready p s) reg.M).run w = true ↔ witnessed p s L w := by
    intro w
    change (gate (ready p s) reg.M).accept
      (w.foldl (gate (ready p s) reg.M).step (true, reg.M.start)) = true ↔ _
    rw [gate_run]
    have base : reg.M.run (w.map Act.verb) = true ↔ L (w.map Act.verb) :=
      ⟨reg.sound _, reg.complete _⟩
    simp only [gate, Bool.true_and, Bool.and_eq_true, List.all_eq_true, ready_iff,
      witnessed, ← base, FinDFA.run]
  exact ⟨gate (ready p s) reg.M, fun w => (correct w).mp, fun w => (correct w).mpr⟩

/-- Arrival-order regularity keeps R6's causal prefix requirement. -/
def witnessTraceRegular (p : Policy α) (s : Store α) (P : RoleProtocol) :
    IsRegular Act (Bool × Option (List String)) (witnessed p s (CausalTrace P)) :=
  gateRegular p s (causalTrace_regular P)

/-- The arrival-order certificate uses a one-symbol stack. -/
def witnessTraceDCFL (p : Policy α) (s : Store α) (P : RoleProtocol) :
    IsTraceDCFL Act (Bool × Option (List String)) Unit (witnessed p s (CausalTrace P)) :=
  (witnessTraceRegular p s P).toTraceDCFL

/-- Store-order regularity checks the completed store used for replay. -/
def witnessStoreRegular (p : Policy α) (s : Store α) (P : RoleProtocol) :
    IsRegular Act (Bool × List String) (witnessed p s (StoreTrace P)) :=
  gateRegular p s (storeTrace_regular P)

/-- Completed-store trace certificate for a fixed evidence context. -/
def witnessStoreDCFL (p : Policy α) (s : Store α) (P : RoleProtocol) :
    IsTraceDCFL Act (Bool × List String) Unit (witnessed p s (StoreTrace P)) :=
  (witnessStoreRegular p s P).toTraceDCFL

end CBCL.Witness
