import LeanCbcl.Keyword
import LeanCbcl.WitnessInstalled
open CBCL CBCL.WitnessSyntax.Installed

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
    IO.println (String.intercalate "\t" [
      k, label (Keywords.classify k), toString (Keywords.authorField k false),
      toString (Keywords.authorField k true), act, toString (check [] none act),
      literal, toString (check [] none literal), toString (Keywords.application k)])
