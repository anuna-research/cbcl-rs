import LeanCbcl.WitnessGate
open CBCL CBCL.VerificationResult CBCL.WitnessGate

private def label : VerificationResult → String
  | valid => "valid"
  | unknown => "unknown"
  | violation => "invalid"

private def slot (mode : String) : VerificationResult :=
  let store : Witness.Store Unit := fun _ => if mode == "unavailable" then none else some ()
  let query (_ : Unit) (_ : Unit) := match mode with
    | "invalid" => violation
    | "unknown" => unknown
    | _ => valid
  let rule := if mode == "plain" then none else some ("pin", query)
  let data := if mode == "plain" || mode == "missing" then none else some ()
  dispatch (resolve store) (prepare rule data)

def main : IO Unit := do
  let cases := ["invalid", "unknown", "valid", "plain", "missing", "unavailable"]
  for base in [violation, unknown, valid] do
    for cast in cases do
      for act in cases do
        let result := meet base (meet (slot cast) (slot act))
        IO.println s!"{label base} {cast} {act} {label result}"
