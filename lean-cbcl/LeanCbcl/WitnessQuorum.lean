import LeanCbcl.WitnessAdmission
import LeanCbcl.ConsensusFree.MultiParent

/-!
# Witness-gated multi-parent bounded counters

The finite catalogue binds each transaction to a complete authenticated act,
its source epoch, resource effects and grounded rule. The context fixes the
genesis, cast, profiles and snapshots. We reuse MultiParent's adversary:
only honest reservation votes check the gate. Byzantine votes remain arbitrary.
-/
set_option autoImplicit false
namespace CBCL.Witness.Quorum
open VerificationResult ConsensusFree.MultiParent ValidatorBudget SealedCheckpoint

variable {α : Type} {V T R f : Nat}

/-- Grounding includes the sealed cast, opener and each operation's own claim.
A scope with no obligation is represented by the true rule. -/
structure Gates (α : Type) (T : Nat) where
  /-- The nomination and its cast obligation. -/
  root : Rule α
  /-- The authenticated allocation that starts the counter. -/
  opener : Rule α
  /-- One fixed rule per transaction identity. -/
  operation : Fin T → Rule α

/-- Only a fully decided positive result permits reservation. -/
def allows : VerificationResult → Bool
  | .valid => true
  | _ => false

/-- Grounded rule for a fully bound operation. -/
def obligation (g : Gates α T) (tx : Fin T) : Rule α :=
  .both g.root (.both g.opener (g.operation tx))

/-- Retain every original authorization check and every numeric guard. -/
def gated (c : Config V T R f) (g : Gates α T) (db : Store α) : Config V T R f :=
  { c with authorized := fun tx => c.authorized tx && allows (eval db (obligation g tx)) }

/-- The external authentication and protocol gate is still mandatory. -/
def Admissible (c : Config V T R f) (g : Gates α T) (db : Store α) (tx : Fin T) : Prop :=
  c.authorized tx = true ∧ Satisfied db g.root ∧ Satisfied db g.opener ∧
    Satisfied db (g.operation tx)

theorem allows_iff (v : VerificationResult) : allows v = true ↔ v = valid := by
  cases v <;> decide

/-- Exact equivalence of the executable gate and the declarative policy. -/
theorem gate_iff (c : Config V T R f) (g : Gates α T) (db : Store α) (tx : Fin T) :
    (gated c g db).authorized tx = true ↔ Admissible c g db tx := by
  simp only [gated, Bool.and_eq_true, allows_iff, valid_iff, obligation, Satisfied, Admissible]

/-- A valid proof alone cannot grant capacity, bypass a release or select
a stale epoch. An honest vote is possible exactly when both gates pass. -/
theorem sign_iff (c : Config V T R f) (g : Gates α T) (db : Store α)
    (s : State V T) (tx : Fin T) {w : Nat} (hw : w ∈ c.committee.core) :
    SignAllowed (gated c g db) s tx w ↔
      SignAllowed c s tx w ∧ Admissible c g db tx := by
  constructor
  · intro h
    obtain ⟨auth, rest⟩ := h hw
    have ok := (gate_iff c g db tx).mp auth
    exact ⟨fun _ => ⟨ok.1,rest⟩,ok⟩
  · rintro ⟨base,ok⟩ _
    exact ⟨(gate_iff c g db tx).mpr ok,(base hw).2⟩

/-- Rust verifies genesis at context creation and records accepted operations in a
nonforking journal. Each decision may have used a different earlier store. -/
def Accepted (db : Store α) (rule : Rule α) : Prop :=
  ∃ before, Extends before db ∧ allows (eval before rule) = true

/-- A valid cached result stays valid. Conversely the current store itself
is a possible verifier input. This says nothing about network availability. -/
theorem accepted_iff (db : Store α) (rule : Rule α) :
    Accepted db rule ↔ Satisfied db rule := by
  rw [← valid_iff]
  constructor
  · rintro ⟨before, grows, accepted⟩
    have ok := (allows_iff _).mp accepted
    exact (terminal_stable grows rule (by simp [ok])).trans ok
  · intro ok
    exact ⟨db, fun _ _ h => h, (allows_iff _).mpr ok⟩

/-- Split registration and budget voting is equivalent to checking the
composed guard in one step, given accessible evidence and a fixed context.
The existential is permission to register, not a claim that a peer has done so. -/
theorem register_then_vote_iff (c : Config V T R f) (g : Gates α T) (db : Store α)
    (s : State V T) (tx : Fin T) {w : Nat} (hw : w ∈ c.committee.core) :
    (Accepted db g.root ∧ Accepted db g.opener ∧ Accepted db (g.operation tx) ∧
      SignAllowed c s tx w) ↔ SignAllowed (gated c g db) s tx w := by
  rw [sign_iff _ _ _ _ _ hw, accepted_iff, accepted_iff, accepted_iff]
  constructor
  · rintro ⟨r,o,a,h⟩
    exact ⟨h,(h hw).1,r,o,a⟩
  · rintro ⟨h,_,r,o,a⟩
    exact ⟨r,o,a,h⟩

/-- Three separate checks at the Rust context and registration boundaries.
Ordinary authorization includes owner authentication and causal admission. -/
def register (c : Config V T R f) (g : Gates α T) (db : Store α) (tx : Fin T) : Bool :=
  c.authorized tx && allows (eval db g.root) && allows (eval db g.opener) &&
    allows (eval db (g.operation tx))

theorem register_iff (c : Config V T R f) (g : Gates α T) (db : Store α) (tx : Fin T) :
    register c g db tx = true ↔ Admissible c g db tx := by
  simp only [register, Bool.and_eq_true, allows_iff, valid_iff, Admissible, and_assoc]

/-- Numeric projection of the split implementation. A reservation can consult
the unchanged budget engine only after registration. Byzantine votes may bypass
both checks. Other commands retain the MultiParent abstraction, which assumes
available authenticated metadata and abstracts transport and journal errors. -/
def splitPerform (c : Config V T R f) (g : Gates α T) (db : Store α) (s : State V T)
    (cmd : Command V T) : Option (State V T) :=
  match cmd with
  | .sign tx w =>
    if w ∈ c.committee.core ∧ register c g db tx ≠ true then none else perform c s (.sign tx w)
  | other => perform c s other

/-- Identical rejection or identical full next state, for every command. -/
theorem split_perform_eq (c : Config V T R f) (g : Gates α T) (db : Store α)
    (s : State V T) (cmd : Command V T) :
    splitPerform c g db s cmd = perform (gated c g db) s cmd := by
  cases cmd with
  | sign tx w =>
    by_cases hw : w ∈ c.committee.core
    · by_cases ok : Admissible c g db tx
      · simp [splitPerform, perform, hw, register_iff, sign_iff c g db s tx hw, ok]
      · simp [splitPerform, perform, hw, register_iff, sign_iff c g db s tx hw, ok]
    · simp [splitPerform, perform, SignAllowed, gated, hw]
  | _ => rfl

/-- Registration and the original budget engine, stopping on a rejected guard. -/
def splitExecute (c : Config V T R f) (g : Gates α T) (db : Store α)
    (s : State V T) : List (Command V T) → Option (State V T)
  | [] => some s
  | cmd :: rest => (splitPerform c g db s cmd).bind (fun t => splitExecute c g db t rest)

/-- Equality for arbitrary finite scripts, including failed prefixes. -/
theorem split_execute_eq (c : Config V T R f) (g : Gates α T) (db : Store α)
    (s : State V T) (cmds : List (Command V T)) :
    splitExecute c g db s cmds = execute (gated c g db) s cmds := by
  induction cmds generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [splitExecute, ConsensusFree.MultiParent.execute, split_perform_eq, ih]

/-- Permission is the only field the composition changes. -/
private def restrictAuth (c : Config V T R f) (a : Fin T → Bool) : Config V T R f :=
  { c with authorized := a }

private theorem lift_step {c : Config V T R f} {a b : Fin T → Bool}
    (implies : ∀ tx, a tx = true → b tx = true) {s t : State V T}
    (st : Step (restrictAuth c a) s t) : Step (restrictAuth c b) s t := by
  cases st with
  | sign tx w allowed =>
    exact .sign s tx w fun hw => ⟨implies tx (allowed hw).1, (allowed hw).2⟩
  | effect tx w h => exact .effect s tx w h
  | fence tx w h => exact .fence s tx w h
  | release tx w h => exact .release s tx w h
  | record v h => exact .record s v h
  | adopt v w h => exact .adopt s v w h
  | replay => exact .replay s

private theorem lift_run {c : Config V T R f} {a b : Fin T → Bool}
    (implies : ∀ tx, a tx = true → b tx = true) {s t : State V T}
    (run : Run (restrictAuth c a) s t) : Run (restrictAuth c b) s t := by
  induction run with
  | refl => exact .refl _
  | next _ st ih => exact .next ih (lift_step implies st)

/-- The proof store can grow between arbitrary protocol steps. Late
delivery neither grants a vote nor changes any journal by itself. -/
inductive Execution (c : Config V T R f) (g : Gates α T) : Store α → State V T → Prop
  | init (db) : Execution c g db initial
  | more {db db' s} : Execution c g db s → Extends db db' → Execution c g db' s
  | next {db s t} : Execution c g db s → Step (gated c g db) s t → Execution c g db t

variable {c : Config V T R f} {g : Gates α T} {db : Store α} {s : State V T}

/-- Moving all consistent evidence deliveries to the front preserves the
run. Every historical honest vote remains authorized under the final store. -/
theorem replay_run (exec : Execution c g db s) : Run (gated c g db) initial s := by
  induction exec with
  | init => exact .refl _
  | next _ st ih => exact .next ih st
  | @more before after s _ grows ih =>
    apply lift_run (c := c) (a := (gated c g before).authorized)
      (b := (gated c g after).authorized) _ ih
    intro tx ok
    simp only [gated, Bool.and_eq_true, allows_iff] at ok ⊢
    rw [terminal_stable grows (obligation g tx) (by simp [ok.2])]
    exact ok

/-- Project away the witness checks. This leaves a legal run of the
original protocol, with the exact same state, balances and certificates. -/
theorem erase_run (exec : Execution c g db s) : Run c initial s :=
  lift_run (c := c) (a := (gated c g db).authorized) (b := c.authorized)
    (fun tx h => ((gate_iff c g db tx).mp h).1) (replay_run exec)

/-- Quorum intersection supplies an honest reservation vote, even if
Byzantine validators vote without inspecting a single witness. -/
theorem operation_admissible (exec : Execution c g db s) {tx : Fin T}
    (qc : operationCert c s tx = true) : Admissible c g db tx := by
  have inv := run_invariant (initial_invariant _) (replay_run exec)
  obtain ⟨w,hw,ha,_⟩ := honest_intersection c.committee _ _
    (of_decide_eq_true qc) (of_decide_eq_true qc)
  exact (gate_iff c g db tx).mp (inv.signature_auth tx w hw ha)

/-- Every final effect carries both its ordinary and evidential justifications. -/
theorem final_admissible (exec : Execution c g db s) {tx : Fin T}
    (qc : finalCert c s tx = true) : Admissible c g db tx :=
  operation_admissible exec (final_operation
    (run_invariant (initial_invariant c) (erase_run exec)) qc)

/-- For a content-bound credential, extract the supplied evidence and the
actual typed fields checked against the finalized proposal's challenge. -/
theorem final_content (exec : Execution c g db s) {tx : Fin T}
    (qc : finalCert c s tx = true) (p : Proposal) (digest : Proposal → String)
    (keys : List (Option String)) (src : Source α)
    (profile : String → List SExpr → α → VerificationResult)
    (bound : g.operation tx = bindContent p digest keys src profile) :
    ∃ args proof, keys.mapM (select (project p)) = some args ∧
      Supplies db proof src ∧ profile (digest (project p)) args proof = valid := by
  have ok := (final_admissible exec qc).2.2.2
  rw [bound] at ok
  exact (bindContent_iff _ _ _ _ _ _).mp ok

/-- Missing or refuted obligations cannot even obtain an operation QC. -/
theorem blocked (exec : Execution c g db s) {tx : Fin T}
    (unresolved : eval db (obligation g tx) ≠ valid) :
    operationCert c s tx = false ∧ finalCert c s tx = false := by
  have bad : ¬ Admissible c g db tx := by
    intro ok
    have h := (gate_iff c g db tx).mpr ok
    simp only [gated, Bool.and_eq_true, allows_iff] at h
    exact unresolved h.2
  exact ⟨Bool.eq_false_iff.mpr (fun qc => bad (operation_admissible exec qc)),
    Bool.eq_false_iff.mpr (fun qc => bad (final_admissible exec qc))⟩

/-- No finalized coordinate is overdrawn, including mint headroom. -/
theorem funded (exec : Execution c g db s) (d : Fin R) : 0 ≤ balance c s d :=
  resource_nonnegative (run_invariant (initial_invariant c) (erase_run exec)) d

private theorem two_costs {a b : Fin T} (distinct : a ≠ b)
    (weight : Fin T → Nat) (xs : List (Fin T)) (ha : a ∈ xs) (hb : b ∈ xs) :
    weight a + weight b ≤ sumOn xs weight := by
  have one (i : Fin T) (ys : List (Fin T)) (h : i ∈ ys) : weight i ≤ sumOn ys weight := by
    induction ys with
    | nil => contradiction
    | cons x ys ih =>
      rw [sumOn_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [sumOn_cons]
    rcases List.mem_cons.mp ha with rfl | ta <;> rcases List.mem_cons.mp hb with rfl | tb
    · contradiction
    · have := one b xs tb
      omega
    · have := one a xs ta
      omega
    · have := ih ta tb
      omega

/-- Even independently valid proofs cannot finalize conflicting spends.
Incoming finalized credits are included, so later funding is allowed. -/
theorem competing_spends (exec : Execution c g db s) {a b : Fin T} (distinct : a ≠ b)
    (d : Fin R) (excess : c.initial d + totalCredit c s d < c.cost a d + c.cost b d) :
    ¬ (finalCert c s a = true ∧ finalCert c s b = true) := by
  rintro ⟨ha,hb⟩
  have debits : c.cost a d + c.cost b d ≤ totalDebit c s d := by
    have h := two_costs distinct (fun tx => if finalCert c s tx then c.cost tx d else 0)
      (List.finRange T) (by simp) (by simp)
    simpa only [ha,hb,if_true] using h
  have safe := funded exec d
  unfold balance at safe
  omega

/-- A finalized transaction cannot also have a cancellation certificate. -/
theorem no_final_cancel (exec : Execution c g db s) {tx : Fin T}
    (fin : finalCert c s tx = true) : cancelCert c s tx ≠ true :=
  final_cancel_exclusive (run_invariant (initial_invariant c) (erase_run exec)) fin

/-- One concrete protocol step is a stutter or one justified, fully funded
business action on the original coordinates. -/
theorem step_composition (exec : Execution c g db s) {t : State V T}
    (st : Step (gated c g db) s t) :
    balance c t = balance c s ∨ ∃ tx, Admissible c g db tx ∧
      (∀ d, (c.cost tx d : Int) ≤ balance c s d) ∧
      (∀ d, balance c t d = balance c s d + c.credit tx d - c.cost tx d) := by
  rcases step_refinement (run_invariant (initial_invariant _) (replay_run exec)) st with
    same | ⟨tx,ok,rest⟩
  · exact .inl same
  · exact .inr ⟨tx,(gate_iff _ _ _ _).mp ok,rest⟩

/-- All coordinates of the initial state are the configured allocations. -/
theorem initial_balance (c : Config V T R f) (d : Fin R) :
    balance c initial d = (c.initial d : Int) := by
  have empty (tx : Fin T) : finalCert c initial tx = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨w,_,ha,_⟩ := honest_intersection c.committee _ _
      (of_decide_eq_true h) (of_decide_eq_true h)
    cases ha
  simp [balance, totalCredit, totalDebit, ConsensusFree.markedNat, empty]

/-- Aggregate arbitrary coordinates, including all accounts' rights or headroom. -/
def total (ds : List (Fin R)) (value : Fin R → Int) := (ds.map value).sum

private theorem total_step {a b : Fin R → Int} {credit cost : Fin R → Nat}
    (ds : List (Fin R)) (step : ∀ d, b d = a d + credit d - cost d) :
    total ds b = total ds a + total ds (fun d => credit d) - total ds (fun d => cost d) := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [step d]
    omega

/-- Any resource sum preserved by every enabled operation is conserved.
For transfers, choose all account rights. For a capped currency, include
the headroom coordinates too, so mint and burn preserve the combined sum. -/
theorem conservation (exec : Execution c g db s) (ds : List (Fin R))
    (balanced : ∀ tx, c.authorized tx = true →
      total ds (fun d => (c.credit tx d : Int)) = total ds (fun d => (c.cost tx d : Int))) :
    total ds (balance c s) = total ds (fun d => c.initial d) := by
  induction exec with
  | init => rw [show balance c initial = _ from funext (initial_balance c)]
  | more _ _ ih => exact ih
  | next prev st ih =>
    rcases step_composition prev st with same | ⟨tx,ok,_,delta⟩
    · rw [same, ih]
    · rw [total_step ds delta, balanced tx ok.1, ih]
      omega

private theorem total_nonnegative (exec : Execution c g db s) (ds : List (Fin R)) :
    0 ≤ total ds (balance c s) := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    change 0 ≤ balance c s d + total ds (balance c s)
    exact Int.add_nonneg (funded exec d) ih

/-- A capped counter with dual rights never crosses either bound.
Initial capacity and conservation are facts about the operation catalogue,
independent of which transactions ever acquire certificates. -/
theorem both_bounds (exec : Execution c g db s) (rights space : List (Fin R))
    (floor ceiling : Int)
    (init : total (rights ++ space) (fun d => (c.initial d : Int)) = ceiling - floor)
    (dual : ∀ tx, c.authorized tx = true →
      total (rights ++ space) (fun d => (c.credit tx d : Int)) =
        total (rights ++ space) (fun d => (c.cost tx d : Int))) :
    floor ≤ floor + total rights (balance c s) ∧
      floor + total rights (balance c s) ≤ ceiling := by
  have eq := (conservation exec _ dual).trans init
  have r := total_nonnegative exec rights
  have h := total_nonnegative exec space
  simp only [total, List.map_append, List.sum_append] at *
  omega

end CBCL.Witness.Quorum
