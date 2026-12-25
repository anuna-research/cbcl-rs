import LeanCbcl.WitnessAdmission
import LeanCbcl.WitnessReport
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

private def report (g : List Edge) (answer : Nat) : Proposal :=
  { header := ⟨"routes", "act", .atom (.symbol "begin"), "@worker",
      "route-42", "publish-result", .atom (.symbol "@dispatch")⟩
    payload := .list []
    params := [.field "output" (number answer),
      .field "input" (input 3 g), .field "program" (.atom (.symbol "shortest-path"))] }

/-- A bounded comparison suite, independent of the proofs for all graphs. -/
def main : IO Unit := do
  for direct in [6, 9, 12] do
    let g : List Edge := [⟨0,1,4⟩, ⟨1,2,5⟩, ⟨0,2,direct⟩]
    for answer in [6,9,12] do
      for labels in [[0,4,answer], [0,3,answer], [1,4,answer]] do
        for path in [[0,1], [2], [1,0], [7]] do
          for mode in ["inline", "ref", "pending", "omitted", "stale"] do
            let r : Receipt := ⟨if mode == "stale" then "other" else "bound", path, labels⟩
            let src : Source Receipt := match mode with
              | "omitted" => .omitted
              | "ref" | "pending" => .ref "object"
              | _ => .inline r
            let db : Store Receipt := fun pin =>
              if pin == "object" && mode == "ref" then some r else none
            let rule := bindContent (report g answer) (fun _ => "bound") keys src (verify 3 g answer)
            let result := Diagnostics.explain db rule
            IO.println (String.intercalate "\t" [text result.verdict, mode,
              toString result.missing.length, serialize (input 3 g),
              toString answer, numbers path, numbers labels])
