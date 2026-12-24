import LeanCbcl.WitnessQuorum

/-!
# Language-scoped witness obligations

The signed dialect selects the semantics, theory, typed goal template and
exact input pins. The caller supplies a validated cast, authenticated fields
and content-checked immutable objects. A changing theory is a new query.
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

/-- CBCL slots in the goal are distinct from theory-local variables. -/
inductive Slot where
  | sender
  | subject
  | field (key : String)

/-- Bind the signer and innermost occupant directly. Named fields come
only from the witness-free authenticated proposal. -/
def bind (p : Proposal) (who : String) : Slot → Option SExpr
  | .sender => some (.atom (.symbol p.header.signer))
  | .subject => some (.atom (.symbol who))
  | .field k => select (project p) (some k)

theorem sender_bound (p : Proposal) (who : String) :
    bind p who .sender = some (.atom (.symbol p.header.signer)) := rfl

theorem no_witness_slot (p : Proposal) (who : String) :
    bind p who (.field "witness") = none := evidence_hidden (project p)

variable {α : Type}

/-- The committed list of imports is known before any dependency arrives.
It resolves atomically, including those inputs used only by a defeater. -/
def assemble (pins : String → List String) (s : Store α) : Store (List α) :=
  fun k => (pins k).mapM s

private theorem mapM_extends {s t : Store α} (grows : Extends s t)
    (ks : List String) (vs : List α) (ok : ks.mapM s = some vs) :
    ks.mapM t = some vs := by
  induction ks generalizing vs with
  | nil => exact ok
  | cons k ks ih =>
    cases h : s k with
    | none => simp [List.mapM_cons, h] at ok
    | some a =>
      cases tl : ks.mapM s with
      | none => simp [List.mapM_cons, h,tl] at ok
      | some rest =>
        simpa [List.mapM_cons, grows k a h, ih rest tl] using
          (show some (a :: rest) = some vs by simpa [List.mapM_cons,h,tl] using ok)

/-- Delivering consistent objects preserves every complete pinned snapshot. -/
theorem assemble_extends {s t : Store α} (pins : String → List String)
    (grows : Extends s t) : Extends (assemble pins s) (assemble pins t) :=
  fun k xs ok => mapM_extends grows (pins k) xs ok

/-- A selected verifier closes over the signed theory and query. The result
is relative to the normalized evidence returned by this implementation. -/
abbrev Engine (α : Type) := List SExpr → List α → List Observation

/-- Ground the language leaf into the existing three-valued witness calculus.
The key identifies one signed list of import pins. -/
def obligation (p : Proposal) (who : String) (inputs : List Slot) (key : String)
    (engine : Option (Engine α)) : Rule (List α) :=
  match inputs.mapM (bind p who), engine with
  | none, _ => .atom violation
  | some _, none => .atom unknown
  | some args, some run => .verify (.ref key) fun imports =>
      native ((run args imports).foldl scan 0)

/-- Precise admission criterion for one language judgement. -/
theorem obligation_iff (s : Store (List α)) (p : Proposal) (who : String)
    (inputs : List Slot) (key : String) (engine : Option (Engine α)) :
    Satisfied s (obligation p who inputs key engine) ↔
    ∃ args run imports, inputs.mapM (bind p who) = some args ∧ engine = some run ∧
      s key = some imports ∧ Permitted (run args imports) := by
  unfold obligation
  cases h : inputs.mapM (bind p who) <;> cases engine <;>
    simp [Satisfied, rust_verdict_eq, verdict_iff]

theorem missing_imports (s : Store α) (pins : String → List String)
    (p : Proposal) (who : String) (inputs : List Slot) (key : String) (engine : Engine α)
    (bound : (inputs.mapM (bind p who)).isSome) (missing : (pins key).mapM s = none) :
    eval (assemble pins s) (obligation p who inputs key (some engine)) = unknown := by
  cases h : inputs.mapM (bind p who) <;> simp [h] at bound
  simp [obligation, h, eval, leaf, assemble, missing]

/-- Applies also to nested all, any and every, with other language leaves. -/
theorem replay {s t : Store α} (pins : String → List String) (grows : Extends s t)
    (rule : Rule (List α)) (terminal : eval (assemble pins s) rule ≠ unknown) :
    eval (assemble pins t) rule = eval (assemble pins s) rule :=
  terminal_stable (assemble_extends pins grows) rule terminal

/-- A finalized transaction guarded by such a judgement has a verifier,
the actual signed inputs and a complete, unopposed positive result. -/
theorem final_language {V T R f : Nat} {c : ConsensusFree.MultiParent.Config V T R f}
    {g : Gates (List α) T} {s : Store (List α)} {state : ConsensusFree.MultiParent.State V T}
    (exec : Execution c g s state) {tx : Fin T}
    (qc : ConsensusFree.MultiParent.finalCert c state tx = true)
    (p : Proposal) (who : String) (inputs : List Slot) (key : String)
    (engine : Option (Engine α))
    (bound : g.operation tx = obligation p who inputs key engine) :
    ∃ args run imports, inputs.mapM (bind p who) = some args ∧ engine = some run ∧
      s key = some imports ∧ Permitted (run args imports) := by
  have ok := (final_admissible exec qc).2.2.2
  rw [bound] at ok
  exact (obligation_iff _ _ _ _ _ _).mp ok

end CBCL.Witness.Language
