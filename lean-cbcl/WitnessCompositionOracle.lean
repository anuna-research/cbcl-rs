import LeanCbcl.WitnessComposition

/-! Generate real policy trees and evidence. Rust parses and admits each row. -/
open CBCL CBCL.Witness CBCL.Witness.Composition CBCL.VerificationResult

private def pin := "f1220" ++ String.ofList (List.replicate 64 '0')
private def absent := "f1220" ++ String.ofList (List.replicate 64 '1')
private def store : Store Unit := fun k => if k == pin then some () else none

private structure Case where
  policy : String
  expr : Expr Unit
  text : String
  data : SExpr

private def leaf (id mode : String) : Case :=
  let k := if mode == "missing" then absent else pin
  let data := SExpr.atom (.symbol id)
  let check := fun value (_ : Unit) =>
    if value != data || mode == "invalid" then violation
    else if mode == "unknown" then unknown else valid
  ⟨s!"(lang probe :pin \"{k}\" {id} {mode})", .call k check, id, data⟩

private def branch (op : Op) (cs : List Case) : Case :=
  let name := if op == .conj then "and" else "or"
  let render := fun (xs : List String) => "(" ++ String.intercalate " " xs ++ ")"
  ⟨render (name :: cs.map Case.policy), .branch op (cs.map Case.expr),
   render (cs.map Case.text), .list (cs.map Case.data)⟩

private def emit (c : Case) : IO Unit := do
  let label := match run store c.expr c.data with
    | valid => "valid"
    | violation => "invalid"
    | unknown => "unknown"
  IO.println s!"{c.policy}\t{c.text}\t{label}"

def main : IO Unit := do
  let ops := [Op.conj, Op.disj]
  let modes := ["invalid","unknown","valid","missing"]
  for op in ops do
    for i in modes do
      let a := leaf "a" i
      emit (branch op [a])
      for j in modes do
        let b := leaf "b" j
        emit (branch op [a,b])
        for k in modes do
          let c := leaf "c" k
          emit (branch op [a,b,c])
          for inner in ops do
            emit (branch op [a,branch inner [b,c]])
            emit (branch op [branch inner [a,b],c])
  let a := leaf "a" "valid"
  let b := leaf "b" "valid"
  let nested := branch .disj [a,branch .conj [a,b]]
  for wrong in [a, branch .conj [], branch .conj [a], branch .conj [a,b],
      branch .conj [a,branch .conj [a]], branch .conj [a,branch .conj [a,b],a]] do
    emit {nested with text := wrong.text, data := wrong.data}
