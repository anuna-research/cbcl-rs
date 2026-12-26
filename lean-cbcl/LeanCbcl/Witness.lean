import LeanCbcl.Lattice.KnowledgeOrder
import LeanCbcl.BoundaryCanonical

/-!
# Immutable witness calls
A pin selects one installed verifier. A check closes over one authenticated
proposal, its signed policy and its evidence. The signed `and` and `or` groups use the
same strong Kleene operations as the protocol. Separate admission gates
for cast, opener and operation remain conjunctive.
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

/-- Attachment insertion anywhere leaves the proposal unchanged. -/
theorem attachment_irrelevant (h : Header) (v proof : SExpr)
    (xs ys : List (Piece SExpr)) :
    project ⟨h, v, xs ++ .field "witness" proof :: ys⟩ = project ⟨h, v, xs ++ ys⟩ := by
  simp [project, clean]

/-- Reordering signed field pairs preserves a fixed layout and its challenge. -/
theorem parameter_permutation (h : Header) (v : SExpr) (a b : List (Piece SExpr))
    (slots : layout (clean a) = layout (clean b))
    (same : (fields (clean a)).Perm (fields (clean b)))
    (unique : ((fields (clean a)).map Prod.fst).Nodup) :
    project ⟨h,v,a⟩ = project ⟨h,v,b⟩ := by
  simp only [project, canonical_permutation _ _ slots same unique]


/-- Binding is a local assumption on these preimages. -/
theorem changed_input_rejects {digest : Proposal → String} {p q : Proposal}
    (binding : digest (project p) = digest (project q) → project p = project q)
    (changed : project p ≠ project q) : digest (project p) ≠ digest (project q) :=
  fun same => changed (binding same)

/-- Installed verifier packages indexed by their semantics pin. -/
abbrev Store (α : Type) := String → Option α

/-- Later installation can fill gaps but never replace a pinned verifier. -/
def Extends {α : Type} (s t : Store α) : Prop :=
  ∀ k x, s k = some x → t k = some x

/-- Prepared gates. Plain and malformed envelopes have constant verdicts.
The host combines gates for the nomination, opener and operation. -/
inductive Rule (α : Type) where
  | atom (v : VerificationResult)
  | verify (pin : String) (call : α → VerificationResult)
  | both (left right : Rule α)
  | either (left right : Rule α)

variable {α : Type}

/-- Operational dispatch on the exact pin. -/
def eval (s : Store α) : Rule α → VerificationResult
  | .atom v => v
  | .verify k run => ((s k).map run).getD unknown
  | .both l r => meet (eval s l) (eval s r)
  | .either l r => join (eval s l) (eval s r)

/-- A verifier must actually be installed and accept the immutable request. -/
def Satisfied (s : Store α) : Rule α → Prop
  | .atom v => v = valid
  | .verify k run => ∃ m, s k = some m ∧ run m = valid
  | .both l r => Satisfied s l ∧ Satisfied s r
  | .either l r => Satisfied s l ∨ Satisfied s r

theorem meet_valid (a b : VerificationResult) : meet a b = valid ↔ a = valid ∧ b = valid := by
  cases a <;> cases b <;> decide

theorem join_valid (a b : VerificationResult) : join a b = valid ↔ a = valid ∨ b = valid := by
  cases a <;> cases b <;> decide

theorem valid_iff (s : Store α) (r : Rule α) : eval s r = valid ↔ Satisfied s r := by
  induction r with
  | atom => rfl
  | verify k run => cases h : s k <;> simp [eval, Satisfied, h]
  | both _ _ l r => simp only [eval, Satisfied, meet_valid, l, r]
  | either _ _ l r => simp only [eval, Satisfied, join_valid, l, r]

theorem admission_iff (s : Store α) (ordinary : VerificationResult) (cast act : Rule α) :
    meet ordinary (meet (eval s cast) (eval s act)) = valid ↔
      ordinary = valid ∧ Satisfied s cast ∧ Satisfied s act := by
  simp only [meet_valid, valid_iff]

theorem replay_mono {s t : Store α} (extendsStore : Extends s t) (r : Rule α) :
    kle (eval s r) (eval t r) := by
  induction r with
  | atom => exact kle_refl _
  | verify k f =>
    cases h : s k with
    | none => simp only [eval, h]; exact unknown_kle _
    | some m => simp only [eval, h, extendsStore k m h]; exact kle_refl _
  | both _ _ il ir => exact meet_knowledge_mono il ir
  | either _ _ il ir => exact join_knowledge_mono il ir

theorem terminal_stable {s t : Store α} (grows : Extends s t) (r : Rule α)
    (terminal : eval s r ≠ unknown) : eval t r = eval s r := by
  have h := replay_mono grows r
  cases a : eval s r <;> cases b : eval t r <;> simp_all [kle]

/-- Pins needed by the applicable gates. -/
def Mentions (pin : String) : Rule α → Prop
  | .atom _ => False
  | .verify k _ => pin = k
  | .both l r | .either l r => Mentions pin l ∨ Mentions pin r

theorem local_agreement {s t : Store α} (r : Rule α)
    (agree : ∀ pin, Mentions pin r → s pin = t pin) : eval s r = eval t r := by
  induction r with
  | atom => rfl
  | verify k f => simp only [eval, agree k rfl]
  | both _ _ il ir | either _ _ il ir =>
    simp only [eval, il (fun k h => agree k (Or.inl h)), ir (fun k h => agree k (Or.inr h))]

end CBCL.Witness
