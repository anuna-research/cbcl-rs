import LeanCbcl.Witness

/-!
# Witness source selectors and the signed proposal

This is the binding step after scope, name, arity and resource checks.
A source selector is interpreted directly against an authenticated proposal.
The other path emits the original signed terms and interprets those terms.
The result is parametric in the adapter, its evidence store and the remaining
unchanged tests. A theory receives its original proposition as opaque data.
-/
set_option autoImplicit false
namespace CBCL.Witness.Surface
open BoundaryCanonical

/-- Inputs whose surface spelling differs from their signed representation. -/
inductive Input where
  | signer
  | payload
  | field (name : String)
  | literal (name : String)

/-- Textual term before lowering. Literal keywords are unambiguous. -/
def source : Input → SExpr
  | .signer => .list [.atom (.symbol "context"), .atom (.symbol "act"), .atom (.symbol "signer")]
  | .payload => .list [.atom (.symbol "context"), .atom (.symbol "act"), .atom (.symbol "content")]
  | .field k => .atom (.keyword k)
  | .literal k => .list [.atom (.symbol "literal"), .atom (.keyword k)]

/-- Original terms retained in canonical dialect bytes. -/
def lower : Input → SExpr
  | .signer => .atom (.symbol "sender")
  | .payload => .list [.atom (.symbol "content")]
  | .field k => .list [.atom (.symbol "content"), .atom (.keyword k)]
  | .literal k => .atom (.keyword k)

/-- Declarative binding on the original, unexpanded act. -/
def bind (p : Proposal) : Input → Option SExpr
  | .signer => some (.atom (.symbol p.header.signer))
  | .payload => some p.payload
  | .field k =>
    if Keywords.application k then (fields (clean p.params)).lookup k else none
  | .literal k => some (.atom (.keyword k))

/-- The two context slots take precedence over act fields in theory questions.
The caller supplies the innermost participant as subject. -/
def slot (p : Proposal) (subject k : String) : Option SExpr :=
  if k = "sender" then bind p .signer
  else if k = "subject" then some (.atom (.symbol subject))
  else bind p (.field k)

theorem sender_slot (p : Proposal) (subject : String) :
    slot p subject "sender" = some (.atom (.symbol p.header.signer)) := rfl

theorem reserved_slot (p : Proposal) (subject k : String)
    (sender : k ≠ "sender") (participant : k ≠ "subject") (h : Keywords.application k = false) :
    slot p subject k = none := by simp [slot, sender, participant, bind, h]

/-- Reading the signed selectors from the canonical projection. -/
def readTerm (p : Proposal) : SExpr → Option SExpr
  | .atom (.symbol "sender") => some (.atom (.symbol p.header.signer))
  | .list [.atom (.symbol "content")] => select (project p) none
  | .list [.atom (.symbol "content"), .atom (.keyword k)] => select (project p) (some k)
  | .atom (.keyword k) => some (.atom (.keyword k))
  | _ => none

/-- A message field, including a key named signer, cannot supply the signer. -/
theorem signer_from_header (p : Proposal) :
    readTerm p (lower .signer) = some (.atom (.symbol p.header.signer)) := rfl

/-- No reserved name can be read with the keyword shorthand. -/
theorem reserved_hidden (p : Proposal) (k : String)
    (h : Keywords.application k = false) :
    readTerm p (lower (.field k)) = none := by
  exact Witness.reserved_hidden (project p) k h

/-- Projection preserves every allowed field value, including a keyword in
value position. Missing fields stay missing. -/
theorem lower_correct (p : Proposal)
    (unique : ((fields (clean p.params)).map Prod.fst).Nodup) (x : Input) :
    readTerm p (lower x) = bind p x := by
  cases x with
  | field k =>
    cases h : Keywords.application k
    · rw [reserved_hidden p k h]
      simp [bind, h]
    · change select (project p) (some k) = _
      simp only [bind, h, ↓reduceIte]
      apply Option.ext
      intro v
      rw [select_iff p k v h unique]
      constructor
      · exact StateKeywordExtraction.lookup_member _ unique k v
      · intro found
        obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp found
        rw [eq]
        simp
  | _ => rfl

/-- A grounded obligation before selecting the changed arguments. Unchanged
terms and an adapter's remaining environment can be captured by the leaves. -/
inductive Check (α : Type) where
  | call (args : List Input) (apply : Option (List SExpr) → Rule α)
  | theory (goal : SExpr) (ask : SExpr → Rule α)
  | both (l r : Check α)
  | either (l r : Check α)
  | every (keys : List String) (body : String → Check α)

variable {α : Type}

/-- Predicate slots are evaluated. Theory goals are passed through verbatim. -/
def ground (get : Input → Option SExpr) : Check α → Rule α
  | .call args apply => apply (args.mapM get)
  | .theory goal ask => ask goal
  | .both l r => .both (ground get l) (ground get r)
  | .either l r => .either (ground get l) (ground get r)
  | .every keys body => .every keys (fun k => ground get (body k))

/-- For all grounded combinations and all immutable evidence stores, the
two binding paths yield the same verdict, including pending evidence. -/
theorem verdict_equivalence (p : Proposal)
    (unique : ((fields (clean p.params)).map Prod.fst).Nodup)
    (store : Store α) (c : Check α) :
    eval store (ground (readTerm p ∘ lower) c) = eval store (ground (bind p) c) := by
  have same : readTerm p ∘ lower = bind p := funext (lower_correct p unique)
  rw [same]

end CBCL.Witness.Surface
