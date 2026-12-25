import LeanCbcl.WitnessEntries

/-! Operator lookup and static type/scope decisions at the decoded boundary.
The Rust side supplies an installed CBCL dialect to the actual guest. -/
open CBCL.Witness.Entries CBCL.Witness.Spindle

private def types : List (String × Kind) :=
  [("integer", .integer), ("string", .text), ("symbol", .symbol), ("bool", .boolean),
   ("keyword", .keyword), ("decimal", .decimal), ("float", .float)]

private def shapes : List (String × List Kind) :=
  types.map (fun (s,k) => (s,[k])) ++
  [("list", []), ("agent-key", [.symbol]), ("number", [.integer,.float,.decimal]),
   ("hlc", [.text]), ("nonnegative", [.integer])]

private def operators := ["describe", "check", "verify", "query", "context",
   "predicate", "given", "always", "normally", "except", "prefer", "and",
   "not", "may", "must", "forbidden"]

def main : IO Unit := do
  let catalogue := operators.map (fun name => (name, ""))
  for t in operators ++ ["missing"] do
    let found := call .describe (catalogue, some t)
    IO.println s!"describe\t{t}\t{found.length}"
  for (sort, ty) in ("any", none) :: types.map (fun (s,k) => (s, some k)) do
    for (shape, kinds) in shapes do
      let ctx : Definition := ⟨true, [("amount", kinds)]⟩
      let ok : Bool := call .check (ctx, [("?amount", ty)])
      IO.println s!"check\tact\t?amount\t{sort}\t{shape}\t{ok}"
    for act in [true, false] do
      let scope := if act then "act" else "cast"
      for slot in ["?signer", "?recipient", "?thread", "?field.recipient", "?sender", "?witness"] do
        let ok : Bool := call .check (⟨act, []⟩, [(slot, ty)])
        IO.println s!"check\t{scope}\t{slot}\t{sort}\t-\t{ok}"
