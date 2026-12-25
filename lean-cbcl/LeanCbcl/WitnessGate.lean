import LeanCbcl.Lattice.KnowledgeOrder

/-!
# Core admission with an opaque verifier

The envelope check returns one of three shapes. A guarded request includes
the signed commitments and its scoped attachments. The core has no operation
for inspecting the verifier's language or manufacturing its verdict.
-/
set_option autoImplicit false
namespace CBCL.WitnessGate
open VerificationResult

/-- Image of envelope preparation on an authenticated candidate. -/
inductive Prepared (Q : Type) where
  | plain
  | malformed
  | guarded (request : Q)

variable {Q : Type}

/-- A partial interpreter. No response means unavailable. -/
abbrev Interpreter (Q : Type) := Q → Option VerificationResult

/-- Protocol dispatch. Only a prepared, guarded request uses the interpreter. -/
def dispatch (run : Interpreter Q) : Prepared Q → VerificationResult
  | .plain => valid
  | .malformed => violation
  | .guarded q => (run q).getD unknown

/-- The ordinary result already covers protocol and role conformance.
Authentication and resolution precede this operation. -/
def admit (ordinary : VerificationResult) (run : Interpreter Q) (p : Prepared Q) :=
  meet ordinary (dispatch run p)

/-- An unguarded protocol is unchanged for every interpreter. -/
theorem plain (v : VerificationResult) (run : Interpreter Q) :
    admit v run .plain = v := by cases v <;> rfl

/-- No interpreter, even one that accepts everything, repairs a bad envelope. -/
theorem malformed (v : VerificationResult) (run : Interpreter Q) :
    admit v run .malformed = violation := by cases v <;> rfl

/-- Exact admission criterion. No verifier can override the ordinary checks. -/
theorem guarded_iff (v : VerificationResult) (run : Interpreter Q) (q : Q) :
    admit v run (.guarded q) = valid ↔ v = valid ∧ run q = some valid := by
  unfold admit
  rw [dispatch]
  cases v <;> cases run q with
  | none => decide
  | some a => cases a <;> decide

/-- Even if the rest of a message is valid, absence can only defer it. -/
theorem unavailable (run : Interpreter Q) (q : Q) (missing : run q = none) :
    admit valid run (.guarded q) = unknown := by
  rw [admit, dispatch, missing]
  rfl

/-- Agreement on guarded inputs suffices for identical admission on an
arbitrary replay, including ordinary rejections and unresolved candidates. -/
theorem replay {left right : Interpreter Q}
    (same : ∀ q, (left q).getD unknown = (right q).getD unknown)
    (xs : List (VerificationResult × Prepared Q)) :
    xs.map (fun x => admit x.1 left x.2) = xs.map (fun x => admit x.1 right x.2) := by
  apply List.map_congr_left
  rintro ⟨v,p⟩ _
  cases p <;> simp [admit, dispatch, same]

/-- A host may add evidence without revising settled results provided
its verifier is monotone in the information order on this request. -/
theorem stable {v : VerificationResult} {left right : Interpreter Q} {p : Prepared Q}
    (grows : kle (dispatch left p) (dispatch right p))
    (done : admit v left p ≠ unknown) :
    admit v right p = admit v left p := by
  have h : kle (admit v left p) (admit v right p) := meet_knowledge_mono (kle_refl v) grows
  cases a : admit v left p <;> cases b : admit v right p <;> simp_all [kle]

end CBCL.WitnessGate
