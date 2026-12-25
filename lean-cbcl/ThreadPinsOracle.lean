import LeanCbcl.ThreadPins

/-! Two definitions share a name. A third entry mislabels A as B. -/
open CBCL CBCL.Threads.Pins CBCL.VerificationResult

def main : IO Unit := do
  let entries : List (Option Entry) :=
    [none, some ⟨some "a", "a"⟩, some ⟨some "b", "b"⟩, some ⟨some "b", "a"⟩]
  let mut output := ""
  for left in entries do
    for right in entries do
      let named := resolve ([left, right].filterMap id)
      for target in [named, some "a", some "b"] do
        for source in [none, some "a", some "b"] do
          output := output.push (match target.map (fun pin => check pin source) with
            | none => 'X'
            | some valid => 'V'
            | some unknown => 'U'
            | some violation => 'I')
  IO.println output
