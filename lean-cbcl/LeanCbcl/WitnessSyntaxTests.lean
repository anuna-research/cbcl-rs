import LeanCbcl.WitnessInstalled

/-! Regression examples use the executable checker connected to the scalar
automaton by Installed.check_correct. -/
namespace CBCL.WitnessSyntax.Tests
open Installed

private def env : List Dialect :=
  [{ baseDialect with name := "d", performatives := [⟨"ship", [], .list []⟩] }]

#guard check env none "(lang d (signed @a (ship @b :witness ((@a :receipt (inline 1))))))"
#guard !check env none "(lang d (signed @a (ship :witness ((@a :receipt)))))"
#guard !check env none "(ship :witness ())"
#guard !check env none "(lang d (witness :witness ()))"
#guard !check env none "(lang missing (tell :witness ()))"
#guard check env none "(tell :field :witness)"
#guard check env none "(tell :field (opaque :witness 3))"
#guard check env none "(tell :witness () :field :witness)"
#guard !check env none "(tell :witness () :witness ())"
#guard !check env none "(tell :witness)"
#guard !check env none "(tell :witness :witness)"
#guard !check env none "(with-roles ((a @a)) :witness () (hello))"
#guard !check env none "(with-roles ((a @a)) :dialect d :witness (inline ()))"
#guard check env none "(with-roles ((a @a)) :dialect d :witness () (hello))"
#guard check env none "(with-roles ((a @a)) (hello))"
#guard check env none "(with-threads ((registry r)) (with-roles ((a @a)) :dialect d (signed @a (hello))))"
#guard check env (some .evidence) "(ref \"pin\")"
#guard !check env (some .evidence) "(ref pin)"
#guard !check env (some .obligation) "(= (content :x) 1) (= #t #f)"
#guard !check env (some .obligation) "(= (content :x) 1"
#guard !check env (some .obligation) "(= \"unterminated 1)"
#guard check env (some .obligation) "(any (= (content) 1) (member (key sender) allowed))"
#guard check env (some .declaration) "(set s (snapshot \"pin\"))"
#guard !check env (some .declaration) "(set s a (snapshot \"pin\"))"
#guard !check env (some .declaration) "(set s (snapshot \"pin\") a)"
#guard !check env (some .declaration) "(witness cast (= (key x y) 1))"
#guard check env (some .declaration) "(witness cast (every p (role r) (= (key p) @a)))"
#guard check env (some .declaration) "(predicate p (a b) (proof-v1 (options \"λ\")))"
#guard !check env (some .declaration) "(predicate p (a 1) (proof-v1))"
#guard !check env (some .declaration) "(predicate p (a) ())"
#guard check env (some .declaration) "(witness (act ship) (verify delivery (content :id)))"

#guard check env (some .declaration) "(lang spindle (predicate p ((arg symbol))) (given (p @a)))"
#guard check env (some .obligation) "(lang spindle (may (mint ?sender)))"
#guard !check env (some .obligation) "(lang spindle (q) (another))"
#guard !check env (some .declaration) "(lang spindle ())"
#guard check env (some .declaration) "(witness (act ship) (all (= 1 1) (lang spindle (q ?sender))))"

end CBCL.WitnessSyntax.Tests
