import LeanCbcl.WitnessScope

/- Independent check of the rule and priority expansion counters. -/
open CBCL.Witness.Scoped

def main : IO Unit := do
  let widths := [0, 1, 2, 15, 16, 17, 255, 256, 257, 2048]
  for budget in [0, 1, 255, 256, 2048] do
    for x in widths do
      for y in widths do
        for z in widths do
          let groups := [[x,y], [z], []]
          let left := (plan budget groups).map toString |>.getD "invalid"
          IO.println s!"{budget} {x} {y} {z} {left}"
