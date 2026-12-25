import LeanCbcl.SameKey

/-! Fixture oracle. Rust signs the actual credentials and envelopes and runs
the pinned Wasm module. Lean receives the expected decoded fixture values. -/
open CBCL CBCL.Witness CBCL.Witness.SameKey

private def issuer := "did:key:z6MkmNL6xksdEJENGk9Z1qqGsY5njKQdjU1UhnUEUvWyQUVX"
private def reviewer := "z6Mko9hTggMwjSTEaJaPUfE6tqcy2xvU6BnNq3e3o8qVBiyH"
private def editor := "z6Mkon3Necd6NkkyfoGoHxid2znGc59LU3K7mubaRcFbLfLX"
private def middle := "2026-07-01T00:00:00Z"

-- Ordered instants. Two spellings represent the same lower bound.
private def instants : List (String × Int) :=
  [("2025-12-31T23:59:59Z", -1), ("2026-01-01T00:00:00Z", 0),
   ("2026-01-01T10:00:00+10:00", 0), (middle, 1),
   ("2026-12-31T23:59:59Z", 2), ("2027-01-01T00:00:00Z", 3)]

private def decoder : Decoder :=
  ⟨fun did => did == issuer, fun s => instants.lookup s⟩

private def topics := ["describe", "check", "verify", "issuer", "at",
  "organisation", "signer", "witness"]

private def policies : List (List SExpr) :=
  let who := SExpr.list [.sym "issuer", .atom (.str issuer)]
  let date := SExpr.list [.sym "at", .atom (.str middle)]
  [declaration issuer middle, [who, date], [.list [.sym "verify", date, who]],
   [.list [.sym "verify", who, date, date]], declaration issuer middle ++ [date],
   [.list [.sym "verify"]], declaration "did:key:bad" middle, declaration issuer "today",
   [.list [.sym "approve", who, date]], [.list [.sym "check"]], [.list [.sym "describe"]]]

-- Only the safe fixture literals above are printed.
private def render : SExpr → String
  | .atom (.symbol s) => s
  | .atom (.str s) => "\"" ++ s ++ "\""
  | .list xs => "(" ++ String.intercalate " " (xs.map render) ++ ")"
  | _ => unreachable!

private def definitions : List (String × Entries.Definition) :=
  [("cast", ⟨false, []⟩), ("open", ⟨true, []⟩),
   ("string", ⟨true, [("organisation", [.text])]⟩),
   ("integer", ⟨true, [("organisation", [.integer])]⟩),
   ("list", ⟨true, [("organisation", [])]⟩),
   ("symbol", ⟨true, [("organisation", [.symbol])]⟩)]

private def review (scenario : String) (other : Bool) : SameKey.Request :=
  let who := if scenario == "issuer" then "other" else issuer
  let subject := "did:key:" ++ if other then editor else reviewer
  let org := if scenario == "organisation" then "Unlisted" else "Sydney"
  let evidence := if scenario == "status" then none else some {
    authenticated := scenario != "signature", signingDID := who, issuer := who,
    subject, organisation := org, accredited := scenario != "unaccredited",
    start := 0, finish := if scenario == "expired" then 1 else 3 : Credential }
  ⟨true, some reviewer, some "Sydney", evidence⟩

private def verdict (xs : List SExpr) (r : SameKey.Request) : String :=
  match verify decoder profile xs r with
  | .valid => "accepted"
  | .violation => "rejected"
  | .unknown => "pending"

def main : IO Unit := do
  let help := topics.map (fun t => (t, ""))
  for t in topics ++ ["missing"] do
    let result := Entries.describe help (some t)
    IO.println s!"describe\t{t}\t{result.length}"
  for xs in policies do
    let text := String.intercalate " " (xs.map render)
    for (label, d) in definitions do
      IO.println s!"check\t{label}\t{text}\t{check decoder profile d xs}"
    IO.println s!"policy\t{text}\t{verdict xs (review "good" false)}"
  for (date, _) in instants do
    for scenario in ["good","issuer","signature","organisation","expired","status","unaccredited"] do
      for other in [false, true] do
        let result := verdict (declaration issuer date) (review scenario other)
        IO.println s!"verify\t{date}\t{scenario}\t{other}\t{result}"
