import LeanCbcl.WitnessAdmission
import LeanCbcl.Serializer

/-! Emit typed challenge, argument and availability cases for the native
profile. The two sides use their own statement representation. The "stale"
case must differ from the computed challenge on each side. -/
open CBCL CBCL.Witness CBCL.Witness.Routes CBCL.RouteCertificate
open CBCL.VerificationResult

private def text : VerificationResult → String
  | valid => "accepted"
  | violation => "rejected"
  | unknown => "pending"

private def numbers (xs : List Nat) : String :=
  serialize (.list (xs.map number))

/-- A bounded comparison suite, independent of the proofs for all graphs. -/
def main : IO Unit := do
  for direct in [6, 9, 12] do
    let g : List Edge := [⟨0,1,4⟩, ⟨1,2,5⟩, ⟨0,2,direct⟩]
    for answer in [6,9,12] do
      for labels in [[0,4,answer], [0,3,answer], [1,4,answer]] do
        for path in [[0,1], [2], [1,0], [7]] do
          for mode in ["inline", "pending", "omitted", "stale"] do
            let r : Receipt := ⟨if mode == "stale" then "other" else "bound", path, labels⟩
            let result := if mode == "omitted" then violation
              else if mode == "pending" then unknown
              else verify 3 g answer "bound" (arguments 3 g answer) r
            IO.println (String.intercalate "\t" [text result, mode, serialize (input 3 g),
              toString answer, numbers path, numbers labels])
