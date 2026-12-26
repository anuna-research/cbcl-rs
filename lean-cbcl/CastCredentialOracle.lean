import LeanCbcl.CastCredential

/-! Compare the decoded nomination checks against fresh signed Rust fixtures. -/
open CBCL CBCL.Witness CBCL.Witness.CastCredential

private def issuer := "did:key:z6MkmNL6xksdEJENGk9Z1qqGsY5njKQdjU1UhnUEUvWyQUVX"
private def atTime := "2026-07-01T00:00:00Z"
private def decoder : SameKey.Decoder :=
  ⟨(· == issuer), fun s => if s = atTime then some 0 else none⟩

private def policy (orgs : List String) (explicitCall := true) : List SExpr :=
  let args : List SExpr := [.list [.atom (.symbol "issuer"), .atom (.str issuer)],
               .list [.atom (.symbol "at"), .atom (.str atTime)],
               .list (.atom (.symbol "universities") :: orgs.map fun s => .atom (.str s))]
  if explicitCall then [.list (.atom (.symbol "verify") :: args)] else args

def main : IO Unit := do
  let a : Row := ⟨"@alice", "Sydney", true⟩
  let b : Row := ⟨"@bob", "Melbourne", true⟩
  let c : Row := ⟨"@carol", "ANU", true⟩
  let orgs := [a.org,b.org,c.org]
  let test := fun (name : String) (forms : List SExpr) (rows : List Row) => do
    let checked := check decoder true forms
    let result := verify checked [a.key,b.key,c.key] rows
    IO.println s!"{name} {checked.isSome} {decide (result = VerificationResult.valid)}"
  let good := policy orgs
  test "valid" good [a,b,c]
  test "permuted" good [c,b,a]
  test "duplicate-key" good [a,b,{c with key := b.key}]
  test "duplicate-org" good [a,b,{c with org := b.org}]
  test "outsider" good [a,b,{c with key := "@dave"}]
  test "unlisted" good [a,b,{c with org := "UWA"}]
  test "missing" good [a,b]
  test "extra" good [a,b,c,a]
  test "challenge" good [a,{b with proofOK := false},c]
  test "too-few" (policy [a.org,b.org]) [a,b,c]
  test "duplicate-list" (policy [a.org,b.org,b.org]) [a,b,c]
  test "flat" (policy orgs false) [a,b,c]
