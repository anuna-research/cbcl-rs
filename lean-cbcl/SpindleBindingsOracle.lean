import LeanCbcl.WitnessEntries

/-! Compare the decoded Lean model with the bundled Wasm module on a
one-fact theory. A different tuple has no conclusions. An unavailable or
ill-typed variable fails before the theory runs. -/
open CBCL.Witness.Spindle

private def samples : List (String × Value × String) :=
  [("integer", .integer 9, "9"),
   ("string", .text "9", "\"9\""),
   ("symbol", .symbol "@bob", "@bob"),
   ("bool", .boolean true, "#t"),
   ("keyword", .keyword "tag", ":tag"),
   ("decimal", .decimal "9", "9m"),
   ("float", .float 0x4022000000000000, "9.0")]

private def emit (slot sort : String) (expected : Value) (claim : String)
    (input : Value) (token : String) : IO Unit := do
  let ctx : Context := ⟨"@alice", true, some "@room", some "t",
    [.field "sender" (some (.symbol "@mallory")), .field "recipient" (some (.symbol "@bob")),
     .field "value" (some input)]⟩
  let ty := if sort == "any" then none else some (kind expected)
  let result : CBCL.VerificationResult := CBCL.Witness.Entries.call .verify
    (ctx, [(slot, ty)], fun vs => if vs == [expected] then [.strict] else [])
  let status := match result with
    | .valid => "valid"
    | .violation => "invalid"
    | .unknown => "unknown"
  IO.println (String.intercalate "\t" [slot, sort, claim, token, status])

def main : IO Unit := do
  for (decl, expected, claim) in samples do
    for (_, input, token) in samples do
      for slot in ["?value", "?field.value"] do
        for sort in [decl, "any"] do
          emit slot sort expected claim input token
    for slot in ["?signer", "?recipient", "?field.recipient", "?thread",
                 "?sender", "?field.thread", "?missing"] do
      emit slot decl expected claim (.integer 9) "9"
  emit "?signer" "symbol" (.symbol "@alice") "@alice" (.integer 9) "9"
  emit "?recipient" "symbol" (.symbol "@room") "@room" (.integer 9) "9"
  emit "?thread" "string" (.text "t") "\"t\"" (.integer 9) "9"
