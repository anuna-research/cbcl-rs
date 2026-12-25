/-! CBCL parameter names, without the leading colon. This classification
applies only in key position. Form-specific options remain local. -/
set_option autoImplicit false
namespace CBCL.Keywords

/-- Semantic role of a key in an act. -/
inductive Class where
  | routing | signer | evidence | bookkeeping | application | invalid
  deriving DecidableEq, Repr

/-- Names consumed by routing and causality. -/
def routingKeys := ["caused-by", "thread", "from", "to", "sender"]
/-- Compiler-owned replacement and escrow parameters. -/
def bookkeepingKeys := ["replaces", "escrow-prev", "escrow-deps", "escrow-nonce"]

/-- Assign exactly one role to an unprefixed name. -/
def classify (k : String) : Class :=
  if k = "" then .invalid
  else if k = "signer" then .signer
  else if k = "witness" then .evidence
  else if routingKeys.contains k then .routing
  else if bookkeepingKeys.contains k then .bookkeeping
  else .application

/-- An application parameter can be selected in an act obligation. -/
def application (k : String) := decide (classify k = .application)

/-- An ordinary dialect without witness obligations can still author :witness. -/
def authorField (k : String) (guarded : Bool) : Bool :=
  match classify k with
  | .application => true
  | .evidence => !guarded
  | _ => false

/-- The full complement of the reserved names, independent of classification order. -/
theorem application_iff (k : String) :
    application k = true ↔ k ≠ "" ∧ k ≠ "signer" ∧ k ≠ "witness" ∧
      k ∉ routingKeys ∧ k ∉ bookkeepingKeys := by
  simp only [application, decide_eq_true_eq, classify, List.contains_iff_mem]
  repeat' split <;> simp_all

theorem guarded_iff (k : String) : authorField k true = application k := by
  unfold authorField application
  cases classify k <;> rfl

theorem signer_reserved (guarded : Bool) : authorField "signer" guarded = false := rfl

end CBCL.Keywords
