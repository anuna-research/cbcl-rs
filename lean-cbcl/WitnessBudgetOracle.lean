import LeanCbcl.WitnessScope

/-! Golden charges for the small Wasmi v1 ABI probes in metered.rs.
The charges are fixtures. Their implementation by the VM is tested,
not derived from a mechanisation of the WebAssembly compiler. -/
open CBCL CBCL.Witness.Budget CBCL.VerificationResult

def countdown (result : VerificationResult) : Machine Nat
  | 0 => .inl result
  | n+1 => .inr n

def mark : VerificationResult → Char
  | .valid => 'V'
  | .violation => 'I'
  | .unknown => 'U'

def main : IO Unit := do
  let mut out := ""
  -- Validation costs 11 for constant results and 10 for the other probes.
  -- Reading and writing guest memory costs three more than validation.
  for (validation, cost, answer) in
      [(11,11,valid), (11,11,unknown), (11,11,violation),
       (10,10,violation), (10,0,violation), (10,13,valid)] do
    for installed in [some "module", some "different", none] do
      for i in [:24] do
        let h : Header := ⟨"module",i+1⟩
        let checked := validate h installed (countdown valid) (validation-1)
        let step := if cost == 0 then fun n => Sum.inr n else countdown answer
        for predicate in [false, true] do
          let binding : Witness.Scoped.Binding Nat := ⟨"test", h, predicate, cost-1⟩
          let name := if predicate then "permit" else "test-policy"
          for attached in [false, true] do
            let verdict := Witness.Scoped.verify (fun n => if n == name then some binding else none)
              name (fun a => if a == "test" then installed else none) step attached
            out := out.push (if checked == violation then 'X' else mark verdict)
  IO.println out
