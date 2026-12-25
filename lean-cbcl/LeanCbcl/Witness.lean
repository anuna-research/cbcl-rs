import LeanCbcl.Lattice.KnowledgeOrder
import LeanCbcl.BoundaryCanonical

/-!
# Proof-carrying acts

The boundary is a recognized, authenticated message and a fixed installed
policy. The ground evaluator operates after parsing, binding the sealed cast,
resolving scalar tests and applying resource checks. Profiles are explicit
pure functions. No claim about signature or digest algorithms is assumed.
-/
set_option autoImplicit false
namespace CBCL.Witness

open VerificationResult BoundaryCanonical

/-- The identity-bearing fields of an authenticated proposal. -/
structure Header where
  /-- Pin of the dialect including all rule declarations. -/
  dialect : String
  /-- Cast or individual act. -/
  scope : String
  /-- Cast bindings, begin or the completed root address. -/
  anchor : SExpr
  /-- Authenticated author. -/
  signer : String
  /-- Protocol instance. -/
  thread : String
  /-- Name of the act. -/
  verb : String
  /-- The signed audience and causal references. -/
  routing : SExpr

/-- Typed proposal, with positional payload and recognized parameter slots. -/
structure Proposal where
  /-- The authenticated context. -/
  header : Header
  /-- The first positional value. -/
  payload : SExpr
  /-- Positional slots interleaved with complete keyword/value pairs. -/
  params : List (Piece SExpr)

/-- Remove only evidence pairs, never a keyword that is a field value. -/
def clean (xs : List (Piece SExpr)) : List (Piece SExpr) :=
  xs.filter (fun x => match x with
    | .field k _ => k != "witness"
    | .positional _ => true)

/-- Structured challenge preimage before encoding. -/
def project (p : Proposal) : Proposal :=
  {p with params := canonical (clean p.params)}

/-- Select the positional payload or one admissible named field.
The installed dialect enforces scope, arity and reserved-name checks too. -/
def select (p : Proposal) : Option String → Option SExpr
  | none => some p.payload
  | some k =>
    if Keywords.application k then (fields p.params).lookup k else none

/-- Attachment insertion anywhere leaves the proposal unchanged. -/
theorem attachment_irrelevant (h : Header) (v proof : SExpr)
    (xs ys : List (Piece SExpr)) :
    project ⟨h, v, xs ++ .field "witness" proof :: ys⟩ = project ⟨h, v, xs ++ ys⟩ := by
  simp [project, clean]

/-- The positional value survives unchanged. -/
theorem payload_preserved (p : Proposal) : select (project p) none = some p.payload := rfl

/-- The witness itself cannot be selected as an application claim. -/
theorem evidence_hidden (p : Proposal) : select p (some "witness") = none := rfl

/-- Even a forged projection cannot expose a reserved parameter. -/
theorem reserved_hidden (p : Proposal) (k : String) (h : Keywords.application k = false) :
    select p (some k) = none := by simp [select,h]

theorem bookkeeping_hidden (p : Proposal) (k : String) (h : k ∈ Keywords.bookkeepingKeys) :
    select p (some k) = none := by
  apply reserved_hidden
  exact Bool.eq_false_iff.mpr (fun allowed => ((Keywords.application_iff k).mp allowed).2.2.2.2 h)

/-- A successful read comes from a real, complete field in the original
message, even if a witness row or a nested payload uses the same name. -/
theorem select_iff (p : Proposal) (k : String) (value : SExpr)
    (allowed : Keywords.application k = true)
    (unique : ((fields (clean p.params)).map Prod.fst).Nodup) :
    select (project p) (some k) = some value ↔ (k, value) ∈ fields (clean p.params) := by
  simp only [select, allowed, ↓reduceIte, project]
  have perm := canonical_preserves (clean p.params)
  constructor
  · intro found
    apply perm.subset
    obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp found
    rw [eq]
    simp
  · intro member
    exact StateKeywordExtraction.lookup_member _ ((perm.map Prod.fst).nodup_iff.mpr unique)
      k value (perm.symm.subset member)

/-- Reordering signed field pairs preserves a fixed layout and its challenge. -/
theorem parameter_permutation (h : Header) (v : SExpr) (a b : List (Piece SExpr))
    (slots : layout (clean a) = layout (clean b))
    (same : (fields (clean a)).Perm (fields (clean b)))
    (unique : ((fields (clean a)).map Prod.fst).Nodup) :
    project ⟨h,v,a⟩ = project ⟨h,v,b⟩ := by
  simp only [project, canonical_permutation _ _ slots same unique]

/-- The model makes binding explicit as a local hypothesis on the two
committed preimages. No global injectivity axiom is introduced. -/
theorem changed_input_rejects {digest : Proposal → String} {p q : Proposal}
    (binding : digest (project p) = digest (project q) → project p = project q)
    (k : Option String) (changed : select (project p) k ≠ select (project q) k) :
    digest (project p) ≠ digest (project q) := by
  intro same
  exact changed (congrArg (fun s => select s k) (binding same))

/-- The evidence store after content addressing and authentication. -/
abbrev Store (α : Type) := String → Option α

/-- A later store can fill gaps but cannot rewrite existing objects. -/
def Extends {α : Type} (s t : Store α) : Prop :=
  ∀ k x, s k = some x → t k = some x

/-- Explicit omission differs from a signed reference awaiting delivery. -/
inductive Source (α : Type) where
  | omitted
  | inline (proof : α)
  | ref (pin : String)

/-- The grounded fragment. N-ary all/any are binary folds. Sealed
occupancies instantiate every. Atomic checks include typed equality,
distinctness and membership after their inputs have been supplied. -/
inductive Rule (α : Type) where
  | atom (v : VerificationResult)
  | verify (source : Source α) (profile : α → VerificationResult)
  | both (left right : Rule α)
  | either (left right : Rule α)
  | every (keys : List String) (body : String → Rule α)

variable {α : Type}

/-- The verdict of one leaf. An unsupported profile returns unknown. -/
def leaf (s : Store α) (check : α → VerificationResult) : Source α → VerificationResult
  | .omitted => violation
  | .inline proof => check proof
  | .ref pin => (s pin).map check |>.getD unknown

/-- Finite conjunction over sealed role occupants. -/
def universal (f : String → VerificationResult) : List String → VerificationResult
  | [] => valid
  | k :: keys => meet (f k) (universal f keys)

/-- One immutable-context evaluation. -/
def eval (s : Store α) : Rule α → VerificationResult
  | .atom v => v
  | .verify source profile => leaf s profile source
  | .both l r => meet (eval s l) (eval s r)
  | .either l r => join (eval s l) (eval s r)
  | .every keys body => universal (fun k => eval s (body k)) keys

/-- Declarative proof obligation, independent of the operational truth tables. -/
def Satisfied (s : Store α) : Rule α → Prop
  | .atom v => v = valid
  | .verify .omitted _ => False
  | .verify (.inline proof) profile => profile proof = valid
  | .verify (.ref pin) profile => ∃ proof, s pin = some proof ∧ profile proof = valid
  | .both l r => Satisfied s l ∧ Satisfied s r
  | .either l r => Satisfied s l ∨ Satisfied s r
  | .every keys body => ∀ k ∈ keys, Satisfied s (body k)

/-- Conjunction requires both checks. -/
theorem meet_valid (a b : VerificationResult) : meet a b = valid ↔ a = valid ∧ b = valid := by
  cases a <;> cases b <;> decide

/-- Disjunction requires at least one check. -/
theorem join_valid (a b : VerificationResult) : join a b = valid ↔ a = valid ∨ b = valid := by
  cases a <;> cases b <;> decide

/-- Waiting for one participant cannot shrink the sealed set. -/
theorem universal_valid (f : String → VerificationResult) (keys : List String) :
    universal f keys = valid ↔ ∀ k ∈ keys, f k = valid := by
  induction keys with
  | nil => simp [universal]
  | cons k ks ih => simp [universal, meet_valid, ih]

/-- Soundness and completeness of the three-valued evaluator for
discharging the declarative obligations of a fixed grounded rule. -/
theorem valid_iff (s : Store α) (r : Rule α) : eval s r = valid ↔ Satisfied s r := by
  induction r with
  | atom => rfl
  | verify src f =>
    cases src with
    | omitted => simp [eval, leaf, Satisfied]
    | inline => rfl
    | ref pin => cases h : s pin <;> simp [eval, leaf, Satisfied, h]
  | both _ _ il ir => simp only [eval, meet_valid, il, ir, Satisfied]
  | either _ _ il ir => simp only [eval, join_valid, il, ir, Satisfied]
  | every _ _ ih => simp only [eval, universal_valid, ih, Satisfied]

/-- A refutation of an alternative requires a refutation of each branch.
A signed omission suffices, an undelivered reference does not. -/
def Refuted (s : Store α) : Rule α → Prop
  | .atom v => v = violation
  | .verify .omitted _ => True
  | .verify (.inline proof) profile => profile proof = violation
  | .verify (.ref pin) profile => ∃ proof, s pin = some proof ∧ profile proof = violation
  | .both l r => Refuted s l ∨ Refuted s r
  | .either l r => Refuted s l ∧ Refuted s r
  | .every keys body => ∃ k ∈ keys, Refuted s (body k)

/-- Either refuted conjunct settles a conjunction. -/
theorem meet_invalid (a b : VerificationResult) :
    meet a b = violation ↔ a = violation ∨ b = violation := by
  cases a <;> cases b <;> decide

/-- A remaining undecided alternative prevents rejection. -/
theorem join_invalid (a b : VerificationResult) :
    join a b = violation ↔ a = violation ∧ b = violation := by
  cases a <;> cases b <;> decide

/-- A refuted universal obligation has an actual counterexample in the cast. -/
theorem universal_invalid (f : String → VerificationResult) (keys : List String) :
    universal f keys = violation ↔ ∃ k ∈ keys, f k = violation := by
  induction keys with
  | nil => simp [universal]
  | cons k ks ih => simp [universal, meet_invalid, ih]

/-- A terminal rejection always has a structural refutation and conversely. -/
theorem invalid_iff (s : Store α) (r : Rule α) : eval s r = violation ↔ Refuted s r := by
  induction r with
  | atom => rfl
  | verify src f =>
    cases src with
    | omitted => simp [eval, leaf, Refuted]
    | inline => rfl
    | ref pin => cases h : s pin <;> simp [eval, leaf, Refuted, h]
  | both _ _ il ir => simp only [eval, meet_invalid, il, ir, Refuted]
  | either _ _ il ir => simp only [eval, join_invalid, il, ir, Refuted]
  | every _ _ ih => simp only [eval, universal_invalid, ih, Refuted]

/-- An unresolved verdict means the current evidence establishes neither side. -/
theorem unknown_iff (s : Store α) (r : Rule α) :
    eval s r = unknown ↔ ¬ Satisfied s r ∧ ¬ Refuted s r := by
  rw [← valid_iff, ← invalid_iff]
  cases eval s r <;> decide

/-- No missing or failing mandatory justification can advance the thread. -/
theorem admission_iff (s : Store α) (ordinary : VerificationResult) (cast act : Rule α) :
    meet ordinary (meet (eval s cast) (eval s act)) = valid ↔
      ordinary = valid ∧ Satisfied s cast ∧ Satisfied s act := by
  simp only [meet_valid, valid_iff]

/-- Pointwise knowledge growth preserves finite universal requirements. -/
theorem universal_mono {a b : String → VerificationResult}
    (h : ∀ k, kle (a k) (b k)) (keys : List String) :
    kle (universal a keys) (universal b keys) := by
  induction keys with
  | nil => exact kle_refl valid
  | cons k ks ih => exact meet_knowledge_mono (h k) ih

/-- Loading immutable evidence can resolve uncertainty but cannot undo
any conclusion for the same rules, statement and deterministic profiles. -/
theorem replay_mono {s t : Store α} (extendsStore : Extends s t) (r : Rule α) :
    kle (eval s r) (eval t r) := by
  induction r with
  | atom => exact kle_refl _
  | verify src f =>
    cases src with
    | omitted => exact kle_refl _
    | inline => exact kle_refl _
    | ref pin =>
      cases h : s pin with
      | none => simp only [eval, leaf, h]; exact unknown_kle _
      | some obj => simp only [eval, leaf, h, extendsStore pin obj h]; exact kle_refl _
  | both _ _ il ir => exact meet_knowledge_mono il ir
  | either _ _ il ir => exact join_knowledge_mono il ir
  | every _ _ ih => exact universal_mono ih _

/-- Under immutable extension both valid and invalid are terminal. -/
theorem terminal_stable {s t : Store α} (grows : Extends s t) (r : Rule α)
    (terminal : eval s r ≠ unknown) : eval t r = eval s r := by
  have h := replay_mono grows r
  cases a : eval s r <;> cases b : eval t r <;> simp_all [kle]

/-- Direct object references of a grounded rule. Snapshot facts and profile
implementations are already fixed when forming the grounded rule. -/
def Mentions (pin : String) : Rule α → Prop
  | .atom _ | .verify .omitted _ | .verify (.inline _) _ => False
  | .verify (.ref k) _ => pin = k
  | .both l r | .either l r => Mentions pin l ∨ Mentions pin r
  | .every keys body => ∃ k ∈ keys, Mentions pin (body k)

/-- Agreement at occupied keys suffices, even for functions that differ
on every key outside the sealed cast. -/
theorem universal_congr {a b : String → VerificationResult} (keys : List String)
    (agree : ∀ k ∈ keys, a k = b k) : universal a keys = universal b keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [universal]
    rw [agree k List.mem_cons_self, ih (fun x h => agree x (List.mem_cons_of_mem _ h))]

/-- Readers only need to agree on the objects referenced by this rule.
Unrelated differences in either local store cannot change the verdict. -/
theorem local_agreement {s t : Store α} (r : Rule α)
    (agree : ∀ pin, Mentions pin r → s pin = t pin) : eval s r = eval t r := by
  induction r with
  | atom => rfl
  | verify src f =>
    cases src with
    | omitted | inline => rfl
    | ref pin => simp only [eval, leaf, agree pin (by exact Eq.refl pin)]
  | both _ _ il ir | either _ _ il ir =>
    simp only [eval, il (fun k h => agree k (Or.inl h)), ir (fun k h => agree k (Or.inr h))]
  | every keys body ih =>
    exact universal_congr keys (fun k hk => ih k (fun pin h => agree pin ⟨k,hk,h⟩))

/-- Readers with matching committed facts agree independently of local
arrival order. No step can read local time. -/
theorem replay_agreement {s t : Store α} (st : Extends s t) (ts : Extends t s) (r : Rule α) :
    eval s r = eval t r := kle_antisymm (replay_mono st r) (replay_mono ts r)

end CBCL.Witness
