import LeanCbcl.WitnessSurface
import LeanCbcl.WitnessFrom
import LeanCbcl.WitnessInstalled

/-! Exercise the message grammar, the authoring boundary, and both
interpretations of a selector. Rust checks actual dialect installation. -/
open CBCL CBCL.Witness CBCL.WitnessSyntax.Installed

private def label : Keywords.Class → String
  | .application => "Application"
  | .routing => "Routing"
  | .evidence => "Evidence"
  | .bookkeeping => "Bookkeeping"
  | .signer => "Signer"
  | .invalid => "Invalid"

private def casesToCheck := Keywords.routingKeys ++ Keywords.bookkeepingKeys ++
  ["signer", "witness", "amount", "pin", "fuel", "claimed-signer", "signer-id",
   "escrow-next", "replaces-id", "subject", "witness-id"]

def main : IO Unit := do
  for k in casesToCheck do
    let value := if k == "witness" then "()" else if k == "caused-by" then "begin" else "@alice"
    let act := s!"(tell :{k} {value})"
    let literal := s!"(tell :label :{k})"
    let p : Proposal := ⟨⟨"ledger", "act", .list [], "@alice", "t", "mint", .list []⟩,
      .list [], [.field k (.atom (.str "pin"))]⟩
    let cut := match From.dynamic (α := Unit) p (· == "pin") "root" "dialect" "field" k with
      | .thread _ => true
      | _ => false
    let visible := (Surface.bind p (.field k)).isSome
    let lowered := (Surface.readTerm p (Surface.lower (.field k))).isSome
    IO.println (String.intercalate "\t" [
      k, label (Keywords.classify k), toString (Keywords.authorField k false),
      toString (Keywords.authorField k true), act, toString (check [] none act),
      literal, toString (check [] none literal), toString visible, toString lowered, toString cut,
      toString (Surface.slot p "@subject" k).isSome])
