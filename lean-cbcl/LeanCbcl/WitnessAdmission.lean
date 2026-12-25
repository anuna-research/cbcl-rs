import LeanCbcl.Witness
import LeanCbcl.RouteCertificate

/-! # Route certificate verifier, separate from CBCL policy syntax -/
set_option autoImplicit false
namespace CBCL.Witness
open VerificationResult

namespace Routes
open CBCL.RouteCertificate

/-- Decoded, nonnegative route proof, with the claimed challenge. -/
structure Receipt where
  /-- Binding supplied by the prover. -/
  challenge : String
  /-- Edge indices from source to destination. -/
  path : List Nat
  /-- Proposed lower bound at each vertex. -/
  labels : List Nat

/-- The concrete integer tag from CBCL's S-expression vocabulary. -/
def number (n : Nat) : SExpr := .atom (.num (Int.ofNat n))

/-- The sequentially indexed graph representation in the Rust example. -/
def input (n : Nat) (g : List Edge) : SExpr :=
  .list (number n :: g.map (fun e => .list [number e.src, number e.dst, number e.cost]))

/-- Expected arguments of the profile for a decoded problem instance. -/
def arguments (n : Nat) (g : List Edge) (output : Nat) : List SExpr :=
  [.atom (.symbol "shortest-path"), input n g, number output]

/-- The profile checks its input schema, challenge and certificate. -/
def verify (n : Nat) (g : List Edge) (output : Nat) (challenge : String)
    (args : List SExpr) (r : Receipt) : VerificationResult :=
  if args = arguments n g output ∧ r.challenge = challenge ∧
      check n g output r.path r.labels = true then valid else violation


/-- Certificate soundness concerns this verifier only. The typed values
are decoded by the adapter before calling the graph checker. -/
theorem admitted_optimal {n output : Nat} {g : List Edge} {challenge : String}
    {args : List SExpr} {r : Receipt}
    (ok : verify n g output challenge args r = valid) :
    args = arguments n g output ∧ r.challenge = challenge ∧ Optimal g 0 (n-1) output := by
  unfold verify at ok
  split at ok
  · rename_i good
    exact ⟨good.1, good.2.1, check_sound good.2.2⟩
  · contradiction

end Routes
end CBCL.Witness
