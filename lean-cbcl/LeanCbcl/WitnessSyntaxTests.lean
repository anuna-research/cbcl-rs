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
#guard !check env none "(tell :signer @mallory)"
#guard !check env none "(lang d (ship :field 1 :signer @mallory))"
#guard check env none "(tell :field :signer)"
#guard check env none "(tell :field (:signer @mallory))"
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
#guard check env (some .declaration) "(predicate p (a b) (lang proof-v1 (options \"λ\")))"
#guard !check env (some .declaration) "(predicate p (a 1) (lang proof-v1 (v)))"
#guard !check env (some .declaration) "(predicate p (a) ())"
#guard check env (some .declaration) "(witness (act ship) (verify delivery (content :id)))"

#guard check env (some .declaration) "(theory mint-policy (lang spindle (predicate p ((arg symbol))) (given (p @a))))"
#guard check env (some .obligation) "(verify mint-policy (may (mint ?sender)))"
#guard !check env (some .obligation) "(lang spindle (q) (another))"
#guard !check env (some .declaration) "(lang spindle ())"
#guard check env (some .declaration) "(witness (act ship) (all (= 1 1) (verify mint-policy (q ?sender))))"

#guard !check env (some .declaration) "(lang spindle (given (p @a)))"
#guard !check env (some .obligation) "(lang spindle (may (mint ?sender)))"
#guard !check env (some .declaration) "(predicate p (a) (native))"
#guard !check env (some .declaration) "(theory p (given x))"

#guard check env (some .declaration) "(witness ship (delivery (context act signer) :id))"
#guard check env (some .obligation) "(all (= :item (literal :fragile)) (delivery :id))"
#guard check env (some .declaration) "(theory policy (lang spindle :pin \"pin\" :fuel 5000 (given ok)))"
#guard check env (some .declaration) "(witness ship (policy (may (send ?sender))))"
#guard !check env (some .obligation) "(delivery (context act signer) (context act))"
#guard !check env (some .declaration) "(predicate p () (lang proof :pin \"pin\" :fuel))"
#guard !check env (some .obligation) "(= (context thread signer) 1)"

end CBCL.WitnessSyntax.Tests
