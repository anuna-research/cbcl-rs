import LeanCbcl.Threads

/-! Independent graph enumeration for the live Rust comparison. -/
open CBCL CBCL.Threads

def main : IO Unit := do
  for width in [1, 2, 3] do
    if h : 0 < width then
      for edges in [:2^(width * width)] do
        let mut line := ""
        for values in [:3^width] do
          let g : Graph width := {
            check := fun i => match (values / 3^i.val) % 3 with
              | 0 => .violation
              | 1 => .unknown
              | _ => .valid
            deps := fun i => (List.finRange width).filter fun j =>
              edges.testBit (i.val * width + j.val)
          }
          line := line.push (match native g ⟨0,h⟩ with
            | .valid => 'V'
            | .unknown => 'U'
            | .violation => 'I')
        IO.println line
