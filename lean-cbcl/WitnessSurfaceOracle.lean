import LeanCbcl.WitnessSurface
import LeanCbcl.Serializer

/-! Each case carries source and signed terms plus the independently computed
surface verdict. The Rust driver parses both and evaluates the actual act. -/
open CBCL CBCL.Witness CBCL.Witness.Surface CBCL.VerificationResult

private def proposal : Proposal :=
  ⟨⟨"records", "act", .list [], "@alice", "t", "publish", .list []⟩,
   .atom (.str "paper"),
   [.field "amount" (.atom (.num 9)), .field "claimed-signer" (.atom (.symbol "@mallory")),
    .field "kind" (.atom (.keyword "draft")), .field "input" (.list [.atom (.num 9)]),
    .field "witness" (.list [])]⟩

private def terms : List Input :=
  [.signer, .payload, .field "amount", .field "claimed-signer", .field "input", .field "kind",
   .field "absent", .literal "draft", .literal "amount"]

private def equals (xs : Option (List SExpr)) : Rule SExpr :=
  match xs with
  | some [a,b] => .atom (if a == b then valid else violation)
  | _ => .atom violation

private def showVerdict : VerificationResult → String
  | valid => "valid"
  | violation => "invalid"
  | unknown => "unknown"

def main : IO Unit := do
  let pending : Check SExpr := .call [] (fun _ => .verify (.ref "later") (fun _ => valid))
  for x in terms do
    for y in terms do
      let test : Check SExpr := .call [x,y] equals
      let render := fun (f : Input → SExpr) => s!"(= {serialize (f x)} {serialize (f y)})"
      for (op, rule) in [("", test), ("all", .both test pending), ("any", .either test pending)] do
        let wrap := fun (s : String) =>
          if op.isEmpty then s else s!"({op} {s} (member @alice pending))"
        let verdict := eval (fun _ => none) (ground (bind proposal) rule)
        IO.println (String.intercalate "\t" [
          wrap (render source), wrap (render lower), showVerdict verdict])
