import LeanCbcl.WitnessTable

/-!
# Rust structural recogniser and grammar equivalence

The certified data files are also the production Rust inputs. This module
models the Rust fold on typed S-expressions, starting a fresh row for each
list. Simulation is quantified over arbitrary finite trees and forests.
It assumes faithful execution of indexing, symbol comparison and traversal.
-/
set_option autoImplicit false
namespace CBCL.WitnessSyntax
open FormalLanguage

/-- Encode already parsed syntax using the finite atom classifier. -/
def tokens : SExpr → SyntaxTree Tag.codec.size
  | .atom a => .atom (Tag.codec.encode (classify a))
  | .list xs => .node (xs.map tokens)

namespace Native

/-- The exact ordered Rust symbol array. All entries use the ASCII symbol alphabet. -/
theorem heads_file :
    (include_str "../../crates/cbcl-core/src/witness/heads.in") =
    "[" ++ String.intercalate "," (heads.map fun x => "\"" ++ x.1 ++ "\"") ++ "]\n" := by
  decide +kernel

/-- Alphabet number returned by the production symbol search and atom dispatch. -/
def tag : Atom → Nat
  | .symbol s =>
    let names := heads.map Prod.fst
    let k := names.idxOf s
    if k < names.length then 4+k else 3
  | .str _ => 1
  | .keyword _ => 2
  | _ => 0

/-- All symbol lengths, including unknown names, have the same classification. -/
theorem tag_correct (a : Atom) : tag a = (Tag.codec.encode (classify a)).val := by
  cases a with
  | symbol s =>
    by_cases h : s ∈ heads.map Prod.fst
    · have known : (heads.map Prod.fst).all (fun name =>
          decide (tag (.symbol name) = (Tag.codec.encode (classify (.symbol name))).val)) =
            true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp known s h)
    · have missing : heads.lookup s = none := by
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        exact bne_iff_ne.mpr fun eq => h (List.mem_map.mpr ⟨p, hp, eq.symm⟩)
      simp only [tag, List.idxOf_lt_length_iff, h, ↓reduceIte, classify, missing]
      rfl
  | _ => rfl

/-- Unpack the exhaustive finite certificate at a single row. -/
theorem row_correct (i : Index) : good i = true :=
  List.all_eq_true.mp table_correct i (List.mem_finRange i)

/-- The bit test in native code has the same meaning at all entry points. -/
theorem accepts_correct (e : Entry) (i : Index) :
    accepts e i = accept e (decode i) := by
  have h := row_correct i
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  cases e
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2

/-- Every classified atom column stays in range and simulates the grammar. -/
theorem atom_correct (i : Index) (a : Atom) :
    cell i (1 + tag a) < 73 ∧
    decode (step i (1 + tag a)) = advance (decode i) (.atom (classify a)) := by
  have h := row_correct i
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  have hit := h.1.2 (Tag.codec.encode (classify a)) (List.mem_finRange _)
  rw [tag_correct]
  simpa only [agrees, Bool.and_eq_true, decide_eq_true_eq, Tag.codec.decode_encode] using hit

/-- All pairs of parent and completed child states simulate the list operation. -/
theorem list_correct (i j : Index) :
    cell i (27 + j.val) < 73 ∧
    decode (step i (27 + j.val)) = advance (decode i) (.node (decode j)) := by
  have h := row_correct i
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  simpa only [agrees, Bool.and_eq_true, decide_eq_true_eq] using h.2 j (List.mem_finRange _)

mutual
 /-- State after consuming one expression from row i. -/
 def tree (i : Index) : SExpr → Index
   | .atom a => step i (1 + tag a)
   | .list xs => step i (27 + (forest 0 xs).val)
 /-- State after traversing a Rust slice of siblings, left to right. -/
 def forest (i : Index) : List SExpr → Index
   | [] => i
   | x :: xs => forest (tree i x) xs
end

/-- Row zero is the empty sibling context. -/
theorem initial_correct : decode 0 = start := by decide

mutual
 theorem tree_correct (e : Entry) (i : Index) (x : SExpr) :
    decode (tree i x) = (grammar e).tree Tag.codec (decode i) (tokens x) := by
  cases x with
  | atom a =>
    simp only [tree, tokens, SummaryGrammar.tree, Tag.codec.decode_encode]
    exact (atom_correct i a).2
  | list xs =>
    simp only [tree, tokens, SummaryGrammar.tree]
    rw [(list_correct _ _).2, forest_correct e 0 xs, initial_correct]
    rfl
 termination_by sizeOf x

 theorem forest_correct (e : Entry) (i : Index) (xs : List SExpr) :
    decode (forest i xs) =
      (grammar e).forest Tag.codec (xs.map tokens) (decode i) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [forest, List.map_cons, SummaryGrammar.forest]
    rw [forest_correct e (tree i x) xs, tree_correct e i x]
 termination_by sizeOf xs
end

/-- For every parsed input forest, the certified Rust table fold and the
deterministic pushdown machine return exactly the same Boolean. -/
theorem rustGrammarEquivalence (e : Entry) (xs : List SExpr) :
    accepts e (forest 0 xs) =
    (witnessGrammarDCFL e).machine.accepts (SyntaxTree.encodeForest (xs.map tokens)) := by
  have h := ((grammar e).compile Tag.codec frames).accepts_encoding (xs.map tokens)
  change _ = (grammar e).accept (frames.decode
    (((grammar e).compile Tag.codec frames).foldForest (xs.map tokens)
      (frames.encode (grammar e).empty))) at h
  rw [SummaryGrammar.compile_forest, frames.decode_encode] at h
  rw [accepts_correct, forest_correct e 0 xs, initial_correct]
  exact h.symm

/-- Single-expression interface called by the Rust program and evidence gates. -/
theorem check_correct (e : Entry) (x : SExpr) :
    accepts e (tree 0 x) =
    (witnessGrammarDCFL e).machine.accepts (SyntaxTree.encode (tokens x)) := by
  simpa only [List.map_cons, List.map_nil, SyntaxTree.encodeForest_single, forest] using
    rustGrammarEquivalence e [x]

end Native
end CBCL.WitnessSyntax
