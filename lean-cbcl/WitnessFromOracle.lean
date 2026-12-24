import LeanCbcl.WitnessFrom

/-! Compare a language using two local names. Each source is independently
selected. We observe both the final verdict and whether the adapter ran. -/
open CBCL CBCL.Witness.From CBCL.VerificationResult

def mint : Witness.Proposal :=
  ⟨⟨"treasury","act",.list [],"@alice","coin","mint",.list []⟩, .list [],
    [.field "cut" (.atom (.str "pin")), .field "amount" (.atom (.num 100))]⟩

def projection : Threads.Projection := ⟨"root","registry","issuers","pin"⟩

def sources : List (Selector Bool) :=
  [.literal true, .literal false, .pinned "pin", .thread projection,
   dynamic mint (· == "pin") "root" "registry" "issuers" "cut",
   .thread {projection with field := "other"}, .pinned "absent",
   dynamic mint (· == "pin") "root" "registry" "issuers" "amount"]

def compareNames (inputs : Inputs Bool) : VerificationResult :=
  if inputs.lookup "left" == some true && inputs.lookup "right" == some false
    then valid else violation

def main : IO Unit := do
  let mut output := ""
  for left in sources do
    for right in sources do
      for reverse in [false,true] do
        for deliver in [false,true] do
          let cuts : Cuts Bool := fun k =>
            if deliver && k == "pin" then some (true, some projection) else none
          let bindings := [("left",left),("right",right)]
          let xs := rows cuts (if reverse then bindings.reverse else bindings)
          let leaf := dispatch xs compareNames
          let called := match native xs with
            | .supplied _ => '1'
            | _ => '0'
          for result in [leaf,join valid leaf,meet violation leaf] do
            let mark := match result with
              | .valid => 'V'
              | .unknown => 'U'
              | .violation => 'I'
            output := (output.push mark).push called
  IO.println output
