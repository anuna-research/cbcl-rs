import LeanCbcl.WitnessBoundary

/-! Compare core dispatch and policy admission with the combined semantics.
Missing verification and an interpreter returning Unknown are separate rows. -/
open CBCL CBCL.WitnessGate CBCL.WitnessBoundary CBCL.VerificationResult

def render : VerificationResult → String
  | valid => "valid"
  | violation => "invalid"
  | unknown => "unknown"

def main : IO Unit := do
  let values := [valid, violation, unknown]
  for v in values do
    let absent : Interpreter Unit := fun _ => none
    for p in [Prepared.plain, .malformed, .guarded ()] do
      IO.println (render (admit v absent p))
    for reply in values do
      IO.println (render (admit v (fun _ => some reply) (.guarded ())))
    let rules : List (CBCL.Witness.Rule Unit) :=
      [.atom valid, .atom violation, .verify (.ref "pending") (fun _ => valid)]
    let s : CBCL.Witness.Store Unit := fun _ => none
    for cast in rules do
      for act in rules do
        let before := meet v (meet (CBCL.Witness.eval s cast) (CBCL.Witness.eval s act))
        let after := admit v (reference s) (.guarded (cast,act))
        IO.println s!"{render before}|{render after}"
