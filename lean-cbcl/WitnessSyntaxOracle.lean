import LeanCbcl.WitnessInstalled

/- Test the structural header with valid digest and installed target fixed.
Digest validity, duplicate targets and role checks are separate Rust tests. -/
open CBCL.WitnessSyntax.Installed

def main : IO Unit := do
  let pin := "\"f12200000000000000000000000000000000000000000000000000000000000000000\""
  for target in ["cast", "review", "(act review)", ":review", ""] do
    for header in ["lang fixture :pin " ++ pin, "lang fixture :fuel " ++ pin,
        "other fixture :pin " ++ pin, "lang :fixture :pin " ++ pin,
        "lang fixture :pin 123", "lang fixture", "lang fixture :pin"] do
      for body in ["", " ()", " (from x (then))", " any :keyword (nested (a 3))"] do
        let form := s!"(witness {target} ({header}{body}))"
        IO.println s!"{check [] (some .declaration) form}\t{form}"
  let call := s!"(lang test :pin {pin} (and) (or))"
  for op in ["and","or","all","any","not"] do
    for target in ["cast","review"] do
      for args in ["", call, call ++ " " ++ call, "x", "()", call ++ " x", "(and)",
          s!"(or {call} (and {call}))", s!"(or {call} (and))", s!"(lang and :pin {pin})"] do
        let form := s!"(witness {target} ({op} {args}))"
        IO.println s!"{check [] (some .declaration) form}\t{form}"
