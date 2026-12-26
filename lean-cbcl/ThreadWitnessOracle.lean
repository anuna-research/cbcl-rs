import LeanCbcl.ThreadWitness

/-! Exercise the active path independently of digest construction, then
compare the deployed verifier on signed, nested accreditation histories. -/
open CBCL CBCL.ThreadWitness

private def code : VerificationResult → Char
  | .valid => 'V'
  | .unknown => 'U'
  | .violation => 'I'

def main (args : List String) : IO Unit := do
  if args == ["paths"] then
    for n in [:6] do
      let mut line := ""
      for x in [:5^n] do
        let path := (List.range n).map fun i => x / 5^i % 5
        line := line.push (if walk [] path then 'V' else 'I')
      IO.println line
    for parent in [1:9] do
      for child in [1:10] do
        for root in [0, 1] do
          IO.println (if descend [0] root parent child then "V" else "I")
  else
    -- 0 fixed, 1 selected, 2 different root, 3 different dialect,
    -- 4 untrusted nomination. Source data itself is unchanged.
    for mode in [:5] do
      for auth in [true, false] do
        for verdict in [VerificationResult.valid, .unknown, .violation] do
          for holds in [true, false] do
            let q : Selection := ⟨if mode == 3 then 9 else 1, if mode == 2 then 9 else 2,
              if mode == 0 then none else some (if mode == 4 then 9 else 3)⟩
            let t : Transcript := ⟨1, 2, 3, auth, verdict, holds⟩
            IO.println s!"{mode} {auth} {code verdict} {holds} {code (verify [] q (some t))}"
