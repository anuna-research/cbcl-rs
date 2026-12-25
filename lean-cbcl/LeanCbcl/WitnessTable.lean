import LeanCbcl.WitnessSyntax
import Lean.Elab.Term

/-!
# Certificate for the production Rust table

Each row gives an acceptance mask followed by transitions for each atom
and each possible completed child. The proof below checks every row,
including entries unreachable from a particular witness entry point.
-/
set_option autoImplicit false
namespace CBCL.WitnessSyntax.Native

/-- Decode the compact state IDs used by the Rust implementation. -/
def states : Array Frame :=
  #[
    (.start, .empty),
    (.bad, .other),
    (.goalOrArgs, .one),
    (.combine, .one),
    (.binderEvery, .one),
    (.binderDistinct, .one),
    (.verifier, .one),
    (.memberTerm, .one),
    (.left, .one),
    (.keyArg, .one),
    (.fieldArg, .one),
    (.contentKey, .one),
    (.collection, .one),
    (.roleArg, .one),
    (.bad, .one),
    (.actArg, .one),
    (.target, .one),
    (.setArg, .one),
    (.predName, .one),
    (.snapArg, .one),
    (.inlineArg, .one),
    (.refArg, .one),
    (.langName, .one),
    (.theoryName, .one),
    (.contextArg, .one),
    (.fieldKey, .one),
    (.soleData, .other),
    (.soleRule, .rows),
    (.bad, .rows),
    (.arguments, .profile),
    (.arguments, .rowKey),
    (.arguments, .names),
    (.bad, .profile),
    (.rule, .profile),
    (.bad, .rowKey),
    (.bad, .names),
    (.oneArg, .profile),
    (.everyDomain, .names),
    (.distinctDomain, .names),
    (.goalOrArgs, .names),
    (.setName, .profile),
    (.setName, .rowKey),
    (.setName, .names),
    (.right, .profile),
    (.right, .rowKey),
    (.right, .names),
    (.term, .names),
    (.fieldKey, .names),
    (.term, .rowKey),
    (.domain, .names),
    (.scope, .names),
    (.condition, .names),
    (.setItems, .names),
    (.params, .names),
    (.snap, .profile),
    (.object, .profile),
    (.object, .rowKey),
    (.object, .names),
    (.langBody, .names),
    (.options, .names),
    (.actPath, .names),
    (.soleRule, .other),
    (.soleDecl, .other),
    (.term, .profile),
    (.condition, .profile),
    (.arguments, .rowValue),
    (.bad, .rowValue),
    (.many, .profile),
    (.everyBody, .names),
    (.everyBody, .profile),
    (.distinctBody, .names),
    (.distinctBody, .profile),
    (.rule, .rowValue),
    (.rule, .names),
    (.decl, .profile),
    (.literals, .profile),
    (.literals, .names),
    (.options, .profile),
    (.pinValue, .profile),
    (.language, .profile),
    (.fuelKey, .profile),
    (.fuelValue, .profile)]

/-- Pack one byte per column for efficient kernel reduction. Input is
the same file consumed by include_bytes! in the Rust recogniser. -/
elab "pack_witness% " arg:term : term => do
  let .lit (.strVal raw) ← Lean.Elab.Term.elabTerm arg none
    | throwError "expected a string literal"
  let rows := raw.splitOn "\n"
  unless rows.length == 83 && rows.getLast? == some "" do
    throwError "expected 82 rows with a final line feed"
  let mut packed : Array Nat := #[]
  for row in rows.take 82 do
    unless row.length == 111 && row.toList.all (fun c => 33 ≤ c.toNat && c.toNat < 115) do
      throwError "bad witness row width or transition byte"
    packed := packed.push (row.toList.foldr (fun c n => n * 256 + c.toNat) 0)
  return Lean.toExpr packed

/-- Literal bytes read at elaboration. Each row is packed little-endian. -/
def source : Array Nat :=
  pack_witness% (include_str "../../crates/cbcl-witness/src/grammar.table")

/-- A checked table state. -/
abbrev Index := Fin 82

/-- Read a printable code from a fixed-width row. -/
def cell (i : Index) (column : Nat) : Nat :=
  ((source[i.val]?.getD 0 >>> (8 * column)) % 256) - 33

/-- Decode an index to the reference grammar. -/
def decode (i : Index) : Frame := states[i.val]?.getD start

/-- The conditional fallback is unreachable by the range theorem. -/
def step (i : Index) (column : Nat) : Index :=
  if h : cell i column < 82 then ⟨cell i column, h⟩ else 0

/-- Bit selection used by the production recogniser. -/
def accepts (entry : Entry) (i : Index) : Bool :=
  let mask := match entry with
    | .declaration => 1
    | .obligation => 2
    | .evidence => 4
  (cell i 0 &&& mask) != 0

/-- Check the bounds in addition to the denotation of each decoded state. -/
def agrees (i : Index) (col : Nat) (x : Child) : Bool :=
  cell i col < 82 && decide (decode (step i col) = advance (decode i) x)

/-- All three entry points and all atom and completed-list columns. -/
def good (i : Index) : Bool :=
  (accepts .declaration i == accept .declaration (decode i)) &&
  (accepts .obligation i == accept .obligation (decode i)) &&
  (accepts .evidence i == accept .evidence (decode i)) &&
  (List.finRange 28).all (fun a => agrees i (1+a.val) (.atom (Tag.codec.decode a))) &&
  (List.finRange 82).all (fun j => agrees i (29+j.val) (.node (decode j)))

-- Check small separate rows of the certificate to bound peak kernel memory.
private theorem rows0 : ([0, 1, 2, 3, 4, 5] : List Index).all good = true := by decide +kernel
private theorem rows6 : ([6, 7, 8, 9, 10, 11] : List Index).all good = true := by decide +kernel
private theorem rows12 : ([12, 13, 14, 15, 16, 17] : List Index).all good = true := by decide +kernel
private theorem rows18 : ([18, 19, 20, 21, 22, 23] : List Index).all good = true := by decide +kernel
private theorem rows24 : ([24, 25, 26, 27, 28, 29] : List Index).all good = true := by decide +kernel
private theorem rows30 : ([30, 31, 32, 33, 34, 35] : List Index).all good = true := by decide +kernel
private theorem rows36 : ([36, 37, 38, 39, 40, 41] : List Index).all good = true := by decide +kernel
private theorem rows42 : ([42, 43, 44, 45, 46, 47] : List Index).all good = true := by decide +kernel
private theorem rows48 : ([48, 49, 50, 51, 52, 53] : List Index).all good = true := by decide +kernel
private theorem rows54 : ([54, 55, 56, 57, 58, 59] : List Index).all good = true := by decide +kernel
private theorem rows60 : ([60, 61, 62, 63, 64, 65] : List Index).all good = true := by decide +kernel
private theorem rows66 : ([66, 67, 68, 69, 70, 71] : List Index).all good = true := by decide +kernel
private theorem rows72 : ([72, 73, 74, 75, 76, 77] : List Index).all good = true := by decide +kernel
private theorem rows78 : ([78, 79, 80, 81] : List Index).all good = true := by decide +kernel

/-- Exhaustive kernel evaluation of the production transition matrix. -/
theorem table_correct : (List.finRange 82).all good = true := by
  have partition : List.finRange 82 =
      [0, 1, 2, 3, 4, 5] ++
      [6, 7, 8, 9, 10, 11] ++
      [12, 13, 14, 15, 16, 17] ++
      [18, 19, 20, 21, 22, 23] ++
      [24, 25, 26, 27, 28, 29] ++
      [30, 31, 32, 33, 34, 35] ++
      [36, 37, 38, 39, 40, 41] ++
      [42, 43, 44, 45, 46, 47] ++
      [48, 49, 50, 51, 52, 53] ++
      [54, 55, 56, 57, 58, 59] ++
      [60, 61, 62, 63, 64, 65] ++
      [66, 67, 68, 69, 70, 71] ++
      [72, 73, 74, 75, 76, 77] ++
      [78, 79, 80, 81] := by decide
  rw [partition]
  simp only [List.all_append, rows0, rows6, rows12, rows18, rows24, rows30, rows36, rows42, rows48, rows54, rows60, rows66, rows72, rows78,
    Bool.and_self]

end CBCL.WitnessSyntax.Native
