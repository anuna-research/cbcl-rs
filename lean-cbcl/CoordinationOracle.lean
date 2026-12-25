import LeanCbcl.Coordination

/-! The Rust side installs concrete dialects and canonicalises its input
indices to this fixed vocabulary. The first four indices are free guards.
Slots 4 and 5 are snapshots. The predicate also consumes proof slot 6.
Rows are encoded as bit sets, so list order and duplicates are immaterial. -/
open CBCL.Coordination

def leaves : List Gate :=
  [.const true, .const false, .slot 0, .both (.slot 1) (.slot 4),
   .both (.slot 2) (.slot 5), .both (.slot 3) (.both (.slot 4) (.slot 6))]

def mask (xs : List Nat) : Nat :=
  (List.range 7).foldl (fun n i => if xs.contains i then n + 2^i else n) 0

def encode (g : Gate) : String :=
  let rows := supports g
  let alternatives := (rows.map mask).mergeSort
  let needed := mask (rows.flatten.filter (· ≥ 4))
  let prices := [4,5,6]
  let best := ((List.range 8).map fun cache =>
    (cheapest g (prices.filter fun i => !(cache.testBit (i - 4)))).getD 9)
  s!"{alternatives}|{needed}|{best}"

/-- Exercise both associations, all conjunctions and disjunctions, all leaves
and repetitions, and both ways to compose two independent choices. -/
def main : IO Unit := do
  for a in leaves do
    for b in leaves do
      for c in leaves do
        for left in [Gate.both, Gate.either] do
          for right in [Gate.both, Gate.either] do
            IO.println (encode (left (right a b) c))
            IO.println (encode (left a (right b c)))
  let a := leaves[3]'(by decide)
  let b := leaves[4]'(by decide)
  let c := leaves[5]'(by decide)
  IO.println (encode (.both (.either a b) (.either b c)))
  for f in List.range 17 do
    let n := 3*f+1
    let q := ((List.range (n+1)).find? (fun k => 2*k > n+f)).getD 0
    IO.println s!"{n}|{f}|{q}"
  for rights in List.range 9 do
    for l in List.range 10 do
      for r in List.range 10 do
        IO.println (decide (l+r ≤ rights))
  let vs := [CBCL.VerificationResult.valid, .violation, .unknown]
  for a in vs do
    for b in vs do
      for c in vs do
        let v := fun i : Nat => if i == 0 then a else if i == 1 then b else c
        for left in [Gate.both, Gate.either] do
          for right in [Gate.both, Gate.either] do
            let first := left (right (.slot 0) (.slot 1)) (.slot 2)
            let second := left (.slot 0) (right (.slot 1) (.slot 2))
            for g in [first, second] do
              IO.println (match CBCL.Witness.eval (fun _ => none) (ground v g) with
                | .valid => "Valid"
                | .violation => "Invalid"
                | .unknown => "Unknown")
  let clauses : List CBCL.R6DCFLPreservation.PredClause :=
    [.single "begin", .single "aa", .anyOf ["aa","bb"], .allOf ["aa","bb"], .allOf ["aa","bb","cc"]]
  let others : List CBCL.R6DCFLPreservation.PredClause :=
    [.single "dd", .single "ee", .anyOf ["dd","ee"], .allOf ["dd","ee"], .allOf ["dd","ee","ff"]]
  for first in clauses do
    for second in others do
      let ps := [first, second]
      for mask in List.range 64 do
        let seen := fun t => mask.testBit (["aa","bb","cc","dd","ee","ff"].idxOf t)
        let enabled := CBCL.R6DCFLPreservation.justified ps seen
        IO.println s!"{(minimumTypes ps).getD 9}|{enabled}"
