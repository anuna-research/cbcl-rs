import LeanCbcl.WitnessInstalled

/-! Cross-language fixtures. The Rust driver supplies all referenced names
and bindings, so semantic failures do not mask the structural comparisons.
Deliberately malformed forms are checked as well as valid recursive forms. -/
open CBCL.WitnessSyntax.Installed

private def report (kind source : String) (ok : Bool) : IO Unit :=
  IO.println (String.intercalate "\t" [kind, toString ok, source])

private def declaration (s : String) : IO Unit :=
  report "declaration" s (check [] (some .declaration) s)

def main : IO Unit := do
  for term in ["sender", "9", "#t", "\"λ\"", "(content)", "(content :input)",
      "(key sender)", "(count cast)", "(count (role reviewer))", "(field sender :x)",
      "(key)", "(key sender sender)", "(content input)", "(count author)",
      "(field sender x)", "()", "(role author)"] do
    for body in [s!"(= {term} 9)", s!"(member {term} accepted)", s!"(verify valid {term} 9)",
        s!"(distinct p cast {term})", s!"(every p (role reviewer) (= {term} (key p)))"] do
      declaration s!"(witness (act review) {body})"
  for body in ["(= 1 1)", "(=)", "(= 1)", "(= 1 1 1)", "(all)", "(any (= 1 1))",
      "(all (= 1 1) (= 1 2))", "(any (= 1 1) (all (= 1 2) (verify valid 3 9)))",
      "(any (= 1 1) (broken))", "(every p cast)", "(every p cast (= p p))",
      "(distinct p (role reviewer) (key p))", "(distinct p (role) 1)", "(verify)"] do
    declaration s!"(witness cast {body})"
  for s in ["(set s)", "(set s 1 #t \"name\")", "(set s (not-a-snapshot))",
      "(set s 1 (snapshot \"pin\"))", "(predicate z () (lang fixture (semantics \"f122012c5a67468a10d023bc52d71990c196e004e5d43782baa592b54cb9bb24d5045\" 5000000)))",
      "(predicate z (arg) (lang fixture (semantics \"f122012c5a67468a10d023bc52d71990c196e004e5d43782baa592b54cb9bb24d5045\" 5000000) (arg :value (1 2))))", "(predicate z (1) (lang fixture (semantics \"f122012c5a67468a10d023bc52d71990c196e004e5d43782baa592b54cb9bb24d5045\" 5000000)))",
      "(predicate z (arg) ())", "(witness (act review) (= 1 1)",
      "(witness cast (= 1 1)) (witness cast (= 1 1))"] do
    declaration s
  for src in ["(theory mint-policy (lang spindle (semantics \"f122012c5a67468a10d023bc52d71990c196e004e5d43782baa592b54cb9bb24d5045\" 5000000) (given x)))",
      "(theory mint-policy (lang spindle (semantics \"f122012c5a67468a10d023bc52d71990c196e004e5d43782baa592b54cb9bb24d5045\" 5000000) (given x) (normally p x y)))",
      "(lang spindle (given x))", "(theory policy (lang 1 (given x)))",
      "(theory policy (lang spindle 1))", "(theory policy (lang spindle ()))",
      "(witness cast (verify mint-policy (accredited ?subject)))",
      "(witness (act review) (any (= 1 2) (verify mint-policy (may (pay ?sender ?amount)))))",
      "(witness cast (verify mint-policy (a) (b)))", "(witness cast (lang spindle))",
      "(witness cast (lang spindle 2))", "(witness cast (verify 1 (q)))"] do
    declaration src
  for data in ["()", "((@a))", "((@a :x 1 :y \"a\"))", "((@a :x (1 2)) (@b :x 0))",
      "(inline ((@a)))", "(@a)", "((@a :x))", "((@a :x 1 :y))", "((1))", "((@a a 1))",
      "(ref 42)", "(ref)", "(inline () ())", "(() (@a))"] do
    let msg := "(with-roles ((author @a) (reviewer @b @c)) :dialect \"pin\" :witness " ++
      data ++ " (signed @a \"sig\" (hello :thread \"t\" :caused-by begin)))"
    let ok := check [] none msg
    unless ok == check [] (some .evidence) data do
      throw (IO.userError s!"wrapper changed evidence classification for {data}")
    report "evidence" data ok
