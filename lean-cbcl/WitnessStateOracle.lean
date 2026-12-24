import LeanCbcl.WitnessState

/-! Independently enumerate typed inputs to a single positive rule or a
direct fact. Compare missing and supplied cuts with live Rust admission. -/
open CBCL CBCL.Witness.StateInput

def columns : List (Column × List Atom) :=
  [(.agentKey,[.symbol "@alice",.symbol "@bob",.symbol "@alice"]),
   (.integer,[.num 7,.num (-1),.num 7]),
   (.text,[.str "@alice",.str "@bob",.str "@alice"]),
   (.boolean,[.bool true,.bool false,.bool true])]

def main : IO Unit := do
  let p : Threads.Projection := ⟨"registry","accreditation","entries","cut"⟩
  let mut line := ""
  for (col, atoms) in columns do
    for mask in [:8] do
      let mut rows := []
      for (atom,i) in atoms.zipIdx do
        if mask.testBit i then
          let some v := StateKeywordExtraction.decode (.atom atom) | throw (IO.userError "scalar expected")
          rows := v :: rows
      for sort in [Parameter.symbol,.integer,.any] do
        let target := if sort = .integer ∨ (sort = .any ∧ col = .integer)
          then Atom.num 7 else Atom.symbol "@alice"
        for unconditional in [false,true] do
          for present in [false,true] do
            let cuts : Witness.From.Cuts (Column × List State.Val) :=
              fun k => if present && k == p.pin then some ((col,rows.eraseDups),some p) else none
            let inputs := Witness.From.rows cuts [("eligible",.pinned p.pin)]
            let result := Witness.From.dispatch inputs (predicate "eligible" sort fun facts =>
              if unconditional || facts.contains target then .valid else .violation)
            line := line.push (match result with
              | .valid => 'V'
              | .unknown => 'U'
              | .violation => 'I')
  IO.println line
