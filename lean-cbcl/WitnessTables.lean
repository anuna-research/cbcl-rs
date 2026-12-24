import LeanCbcl.WitnessSyntax

/-! Regenerate the small Rust transition matrix by saturation. The checked
decoder is separate, so neither saturation nor the generator is trusted. -/
open CBCL.WitnessSyntax

private def closure : Nat → List Frame → IO (List Frame)
  | 0, _ => throw (IO.userError "could not saturate witness grammar")
  | n+1, states => do
    let children := (Tag.values.map Child.atom) ++ (states.map Child.node)
    let grown := states.foldl (fun acc p => children.foldl
      (fun out x => let t := advance p x; if out.contains t then out else out ++ [t]) acc) states
    if grown == states then return grown
    closure n grown

private def flags (f : Frame) : Nat :=
  (accept .declaration f).toNat + 2 * (accept .obligation f).toNat +
    4 * (accept .evidence f).toNat

private def row (states : List Frame) (s : Frame) : String :=
  let children := (Tag.values.map Child.atom) ++ (states.map Child.node)
  let columns := flags s :: children.map (fun c => states.idxOf (advance s c))
  String.ofList (columns.map fun n => Char.ofNat (n + 33))

def main (args : List String) : IO Unit := do
  let states ← closure (Phase.values.length * Aux.values.length + 1) [start]
  if states.length > 94 then throw (IO.userError "state alphabet exceeds printable ASCII")
  let matrix := String.join (states.map (fun s => row states s ++ "\n"))
  let names := "[" ++ String.intercalate "," (heads.map fun x => "\"" ++ x.1 ++ "\"") ++ "]\n"
  match args with
  | [] => IO.print matrix
  | ["--heads"] => IO.print names
  | ["--states"] =>
    for s in states do IO.println s!"{repr s.1} {repr s.2}"
  | ["--check"] =>
    for (name, contents) in [("grammar.table", matrix), ("heads.in", names)] do
      let path := "../crates/cbcl-core/src/witness/" ++ name
      unless (← IO.FS.readFile path) == contents do
        throw (IO.userError s!"witness grammar drift in {path}")
  | _ => throw (IO.userError "expected --check, --heads, --states or no argument")
