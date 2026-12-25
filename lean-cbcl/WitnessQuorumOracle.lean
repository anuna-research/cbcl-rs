import LeanCbcl.WitnessQuorum

/-! Compare the real quorum runtime with a synchronized four-replica execution.
Three honest voters sign each batch. The fourth validator stays silent.
The only transactions spend initial allocations, never incoming credits. -/
namespace CBCL.Witness.Quorum.Oracle
open VerificationResult ConsensusFree.MultiParent ValidatorBudget

def committee : Committee 1 where
  core := [0,1,2]
  others := [3]
  distinct := by decide
  core_size := by decide
  other_size := by decide

-- Treasury rights, treasury headroom and Bob's rights. Other accounts stay zero.
def amount (tx : Fin 5) : Nat := if tx.val = 3 then 50 else 600
def config : Config 0 5 3 1 where
  graph := { lower := fun _ => [] }
  committee := committee
  initial d := if d.val = 2 then 0 else 1000
  manifest _ := {
    held := fun _ => false
    refunded := fun _ => false
    credited := fun _ => false
    allocation := fun _ => 0
    authorized := false }
  opVersion _ := 0
  cost tx d := if d.val = (if tx.val = 4 then 1 else 0) then amount tx else 0
  credit tx d := if d.val = (if tx.val = 4 then 0 else if tx.val = 3 then 1 else 2)
    then amount tx else 0
  authorized _ := true
  cancelAuthorized _ := true
  disjoint := by decide

-- Discharge the allocation and catalogue premises for this exact example.
example {g : Gates Bool 5} {db : Store Bool} {s : State 0 5}
    (exec : Execution config g db s) :
    0 ≤ 0 + total [0,2] (balance config s) ∧
      0 + total [0,2] (balance config s) ≤ 2000 :=
  both_bounds exec [0,2] [1] 0 2000 (by decide) (by decide)

def gates : Gates Bool 5 where
  root := .atom valid
  opener := .atom valid
  operation tx := if tx.val = 0 then .verify "permit" (fun ok => if ok then valid else violation)
    else .atom (if tx.val = 1 then violation else valid)

def store (known : Bool) : Store Bool := fun key =>
  if known && key == "permit" then some true else none

def showVerdict : VerificationResult → String
  | .valid => "valid"
  | .unknown => "unknown"
  | _ => "invalid"

abbrev Action := String × Fin 5
def run (actions : List Action) : IO Unit := do
  let mut s : State 0 5 := initial
  let mut known := false
  for (action,tx) in actions do
    if action == "deliver" then known := true
    let c := gated config gates (store known)
    let verdict := eval (store known) (obligation gates tx)
    let batch : List (Command 0 5) := committee.core.map fun w =>
      match action with
      | "sign" => .sign tx w
      | "effect" => .effect tx w
      | "cancel" => .fence tx w
      | "release" => .release tx w
      | _ => .replay
    let result := execute c s batch
    s := result.getD s
    IO.println (String.intercalate " " [action, toString tx.val, showVerdict verdict,
      toString result.isSome, toString (operationCert c s tx), toString (finalCert c s tx),
      toString (cancelCert c s tx), toString (balance c s 0), toString (balance c s 1),
      toString (balance c s 2)])
  IO.println "reset"

-- Exhaust all combinations of the two ordinary authorization outcomes and the
-- three verdicts at each boundary. Every tested operation fits the initial budget.
def matrix : IO Unit := do
  let verdicts := [valid, unknown, violation]
  for authorized in [true, false] do
    for root in verdicts do
      for opener in verdicts do
        for act in verdicts do
          let g : Gates Bool 5 := ⟨.atom root, .atom opener, fun _ => .atom act⟩
          let c := { config with authorized := fun _ => authorized }
          let result := perform (gated c g (store true)) initial (.sign 2 0)
          IO.println (String.intercalate " " ["gate", toString authorized, showVerdict root,
            showVerdict opener, showVerdict act, toString result.isSome])

def trace : IO Unit := do
  matrix
  run [("sign",0), ("sign",1), ("deliver",0), ("effect",0), ("sign",0),
    ("sign",2), ("effect",0), ("effect",0), ("cancel",0), ("sign",3), ("effect",3),
    ("sign",4), ("effect",4), ("sign",2)]
  run [("sign",2), ("deliver",0), ("sign",0), ("cancel",2), ("effect",2),
    ("release",2), ("sign",0), ("effect",0)]
  for i in [0,2,3,4] do
    for j in [0,2,3,4] do
      run [("deliver",0), ("sign",i), ("sign",j), ("effect",j), ("effect",i)]

end CBCL.Witness.Quorum.Oracle

def main : IO Unit := CBCL.Witness.Quorum.Oracle.trace
