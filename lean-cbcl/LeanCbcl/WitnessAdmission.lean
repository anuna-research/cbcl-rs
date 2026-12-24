import LeanCbcl.Witness
import LeanCbcl.RouteCertificate

/-!
# Witness admission, replay and two applications

The model takes a well-formed proposal, a fixed profile and a host verdict.
The profile need not be an identity verifier. Route optimality is proved from
the submitted certificate. Accreditation is relative to an identified issuer
and the results of an external presentation verifier.
-/
set_option autoImplicit false
namespace CBCL.Witness

open VerificationResult
variable {α : Type}

/-- Arrival logs can contain duplicates. Every occurrence of a fixed pin
must resolve to the same verified object. -/
def Consistent (log : List (String × α)) : Prop :=
  ∀ k a b, (k,a) ∈ log → (k,b) ∈ log → a = b

/-- Recover immutable evidence from its arrival log. -/
def store (log : List (String × α)) : Store α := fun k => log.lookup k

/-- Agreement with set membership follows from consistency, without an
assumption about delivery order or duplicate suppression. -/
theorem store_iff {log : List (String × α)} (ok : Consistent log) (k : String) (a : α) :
    store log k = some a ↔ (k,a) ∈ log := by
  induction log with
  | nil => simp [store]
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    have sub : Consistent rest := fun i x y hx hy =>
      ok i x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
    by_cases same : k = key
    · subst key
      constructor
      · intro found
        have eq : value = a := by simpa [store] using found
        subst a
        exact List.mem_cons_self
      · intro member
        have eq := ok k value a List.mem_cons_self member
        simp [store, eq]
    · simpa [store, List.lookup, same, show (k == key) = false by simpa using same] using ih sub

/-- Agreement needs only identical facts. Lists can be permuted, duplicated
or interleaved with repeated deliveries. -/
theorem delivery_independent {l r : List (String × α)} (hl : Consistent l) (hr : Consistent r)
    (same : ∀ row, row ∈ l ↔ row ∈ r) (rule : Rule α) :
    eval (store l) rule = eval (store r) rule := by
  apply replay_agreement
  · exact fun k x hx => (store_iff hr k x).mpr ((same _).mp ((store_iff hl k x).mp hx))
  · exact fun k x hx => (store_iff hl k x).mpr ((same _).mpr ((store_iff hr k x).mp hx))

/-- A received opening object must be the one named by the source. -/
def Supplies (s : Store α) (proof : α) : Source α → Prop
  | .omitted => False
  | .inline supplied => supplied = proof
  | .ref pin => s pin = some proof

/-- Evidence-backed validity always produces a concrete, checked object. -/
theorem verify_iff (s : Store α) (src : Source α) (f : α → VerificationResult) :
    Satisfied s (.verify src f) ↔ ∃ obj, Supplies s obj src ∧ f obj = valid := by
  cases src <;> simp [Satisfied, Supplies]

/-- Missing bytes defer a referenced leaf independently of its verifier. -/
theorem awaiting_reference {s : Store α} {pin : String} (missing : s pin = none)
    (profile : α → VerificationResult) :
    eval s (.verify (.ref pin) profile) = unknown := by
  simp [eval, leaf, missing]

/-- The verifier is called only once the complete argument tuple is present.
All selectors read exactly the proposal used for the challenge. -/
def bindContent (p : Proposal) (digest : Proposal → String) (selectors : List (Option String))
    (src : Source α) (verify : String → List SExpr → α → VerificationResult) : Rule α :=
  match selectors.mapM (select (project p)) with
  | none => .atom violation
  | some args => .verify src (verify (digest (project p)) args)

/-- An admitted application entails both possession of evidence and a
successful check on the actual typed arguments of the authenticated proposal. -/
theorem bindContent_iff (s : Store α) (p : Proposal) (digest : Proposal → String)
    (keys : List (Option String)) (src : Source α)
    (f : String → List SExpr → α → VerificationResult) :
    Satisfied s (bindContent p digest keys src f) ↔
      ∃ args proof, keys.mapM (select (project p)) = some args ∧
        Supplies s proof src ∧ f (digest (project p)) args proof = valid := by
  unfold bindContent
  cases h : keys.mapM (select (project p)) with
  | none => simp [Satisfied]
  | some args => simp [verify_iff]

/-- Lift any profile's soundness theorem through the admission gate. The
conclusion refers to the selected values and the actual supplied object.
The verifier may reject true claims when their proofs are insufficient. -/
theorem admitted_claim {s : Store α} {p : Proposal} {digest : Proposal → String}
    {keys : List (Option String)} {src : Source α} {ordinary : VerificationResult}
    {cast : Rule α} {f : String → List SExpr → α → VerificationResult}
    (claim : String → List SExpr → α → Prop)
    (sound : ∀ challenge args obj, f challenge args obj = valid → claim challenge args obj)
    (h : meet ordinary (meet (eval s cast) (eval s (bindContent p digest keys src f))) = valid) :
    ordinary = valid ∧ Satisfied s cast ∧
      ∃ args obj, keys.mapM (select (project p)) = some args ∧
        Supplies s obj src ∧ claim (digest (project p)) args obj := by
  obtain ⟨base,castOk,actOk⟩ := (admission_iff _ _ _ _).mp h
  obtain ⟨args,obj,selected,supplied,ok⟩ := (bindContent_iff _ _ _ _ _ _).mp actOk
  exact ⟨base,castOk,args,obj,selected,supplied,sound _ _ _ ok⟩

/-- Sealed author and reviewers. The predicate receives the proposed
affiliation of the same subject that is checked for distinctness. -/
def review (author : String) (reviewers universities : List String) (org : String → String)
    (source : String → Source α) (profile : String → String → α → VerificationResult) : Rule α :=
  let keys := author :: reviewers
  .both (.atom (if reviewers.length = 2 ∧ keys.Nodup ∧ (keys.map org).Nodup then valid else violation))
    (.every keys (fun k =>
      .both (.atom (if org k ∈ universities then valid else violation))
        (.verify (source k) (profile k (org k)))))

/-- Separate the trusted issuer check from the allowed organisation set.
The proof treats cryptographic verification as a deterministic port. -/
theorem review_iff (s : Store α) (author : String) (reviewers universities : List String)
    (org : String → String) (source : String → Source α)
    (profile : String → String → α → VerificationResult) :
    eval s (review author reviewers universities org source profile) = valid ↔
      (reviewers.length = 2 ∧ (author :: reviewers).Nodup ∧
        ((author :: reviewers).map org).Nodup) ∧
      ∀ k ∈ author :: reviewers, org k ∈ universities ∧
        ∃ obj, Supplies s obj (source k) ∧ profile k (org k) obj = valid := by
  rw [valid_iff]
  simp only [review, Satisfied, verify_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]

namespace Routes
open CBCL.RouteCertificate

/-- Decoded, nonnegative route proof, with the claimed challenge. -/
structure Receipt where
  /-- Binding supplied by the prover. -/
  challenge : String
  /-- Edge indices from source to destination. -/
  path : List Nat
  /-- Proposed lower bound at each vertex. -/
  labels : List Nat

/-- The concrete integer tag from CBCL's S-expression vocabulary. -/
def number (n : Nat) : SExpr := .atom (.num (Int.ofNat n))

/-- The sequentially indexed graph representation in the Rust example. -/
def input (n : Nat) (g : List Edge) : SExpr :=
  .list (number n :: g.map (fun e => .list [number e.src, number e.dst, number e.cost]))

/-- Expected arguments of the profile for a decoded problem instance. -/
def arguments (n : Nat) (g : List Edge) (output : Nat) : List SExpr :=
  [.atom (.symbol "shortest-path"), input n g, number output]

/-- The profile checks its input schema, challenge and certificate. -/
def verify (n : Nat) (g : List Edge) (output : Nat) (challenge : String)
    (args : List SExpr) (r : Receipt) : VerificationResult :=
  if args = arguments n g output ∧ r.challenge = challenge ∧
      check n g output r.path r.labels = true then valid else violation

/-- The three selectors in the actual `publish-result` clause. -/
def keys : List (Option String) := [some "program", some "input", some "output"]

/-- An admitted report guarantees optimality for the graph and answer
selected from that act. The proof also recovers the committed receipt. -/
theorem admitted_optimal {s : Store Receipt} {p : Proposal} {digest : Proposal → String}
    {n output : Nat} {g : List Edge} {src : Source Receipt}
    {ordinary : VerificationResult} {cast : Rule Receipt}
    (h : meet ordinary (meet (eval s cast)
      (eval s (bindContent p digest keys src (verify n g output)))) = valid) :
    ordinary = valid ∧ Satisfied s cast ∧
    keys.mapM (select (project p)) = some (arguments n g output) ∧
    (∃ r, Supplies s r src ∧ r.challenge = digest (project p)) ∧
    Optimal g 0 (n-1) output := by
  have sound : ∀ challenge args r, verify n g output challenge args r = valid →
      args = arguments n g output ∧ r.challenge = challenge ∧ Optimal g 0 (n-1) output := by
    intro challenge args r ok
    unfold verify at ok
    split at ok
    · rename_i good
      exact ⟨good.1, good.2.1, check_sound good.2.2⟩
    · contradiction
  obtain ⟨base,castOk,args,r,selected,supplied,shape,linked,optimal⟩ :=
    admitted_claim (fun c a (obj : Receipt) =>
      a = arguments n g output ∧ obj.challenge = c ∧ Optimal g 0 (n-1) output) sound h
  exact ⟨base,castOk,shape ▸ selected,⟨r,supplied,linked⟩,optimal⟩

end Routes
end CBCL.Witness
