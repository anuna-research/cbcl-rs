import LeanCbcl.Witness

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

/-- A host may install missing packages without revising settled results provided
its verifier is monotone in the information order on this request. -/
theorem stable {v : VerificationResult} {left right : Interpreter Q} {p : Prepared Q}
    (grows : kle (dispatch left p) (dispatch right p))
    (done : admit v left p ≠ unknown) :
    admit v right p = admit v left p := by
  have h : kle (admit v left p) (admit v right p) := meet_knowledge_mono (kle_refl v) grows
  cases a : admit v left p <;> cases b : admit v right p <;> simp_all [kle]


variable {M E : Type}

/-- A prepared call closes over the immutable policy and authenticated proposal.
Presence of the attachment must agree with the declaration for this target. -/
def prepare : Option (String × (E → M → VerificationResult)) → Option E →
    Prepared (String × (M → VerificationResult))
  | none, none => .plain
  | some (pin, run), some data => .guarded (pin, run data)
  | _, _ => .malformed

/-- Resolve the exact verifier package or leave this call pending. -/
def resolve (s : Witness.Store M) : Interpreter (String × (M → VerificationResult)) :=
  fun (pin, run) => (s pin).map run

/-- Concrete envelope dispatch agrees with the gates used by the replay
and counter proofs, including malformed envelopes and unavailable packages. -/
def gate : Prepared (String × (M → VerificationResult)) → Witness.Rule M
  | .plain => .atom valid
  | .malformed => .atom violation
  | .guarded (pin, run) => .verify pin run

theorem dispatch_eq (s : Witness.Store M) (p : Prepared (String × (M → VerificationResult))) :
    dispatch (resolve s) p = Witness.eval s (gate p) := by
  cases p with
  | plain | malformed => rfl
  | guarded q => cases q; rfl

theorem prepare_iff (s : Witness.Store M)
    (decl : Option (String × (E → M → VerificationResult))) (data : Option E) :
    dispatch (resolve s) (prepare decl data) = valid ↔
    (decl = none ∧ data = none) ∨
    ∃ pin run e m, decl = some (pin,run) ∧ data = some e ∧ s pin = some m ∧ run e m = valid := by
  rw [dispatch_eq, Witness.valid_iff]
  cases decl with
  | none => cases data <;> simp [prepare, gate, Witness.Satisfied]
  | some q =>
    obtain ⟨pin,run⟩ := q
    cases data <;> simp [prepare, gate, Witness.Satisfied, and_assoc]

theorem both_iff (s : Witness.Store M) (ordinary : VerificationResult)
    (cast act : Prepared (String × (M → VerificationResult))) :
    meet ordinary (meet (dispatch (resolve s) cast) (dispatch (resolve s) act)) = valid ↔
    ordinary = valid ∧ Witness.Satisfied s (gate cast) ∧ Witness.Satisfied s (gate act) := by
  rw [dispatch_eq, dispatch_eq, Witness.admission_iff]

end CBCL.WitnessGate
