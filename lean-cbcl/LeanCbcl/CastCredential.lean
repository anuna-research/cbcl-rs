import LeanCbcl.SameKey

/-!
# Peer review nominations

The decoder authenticates the issuer, parses the eligibility instant and
validates each presentation for its key, institution and proposal. The role
decoder yields one author and two reviewers. This model checks the explicit
call and shows that successful presentations cover the cast exactly once.
-/
set_option autoImplicit false

namespace CBCL.Witness.CastCredential
open VerificationResult

/-- Read exactly one verification call. Use the journal's issuer and time decoder. -/
def check (dec : SameKey.Decoder) (castScope : Bool) (forms : List SExpr) :
    Option (List String) :=
  match forms with
  | [.list [.atom (.symbol "verify"), issuer, atArg,
      .list (.atom (.symbol "universities") :: names)]] => do
    guard castScope
    let _ ← SameKey.parse dec SameKey.profile true
      [.list [.atom (.symbol "verify"), issuer, atArg]]
    let orgs ← names.mapM fun x => match x with
      | .atom (.str s) => some s
      | _ => none
    guard (3 ≤ orgs.eraseDups.length)
    return orgs
  | _ => none

/-- A presentation after external JOSE and credential validation. -/
structure Row where
  /-- Nominated CBCL key. -/
  key : String
  /-- Affiliation in the presentation row. -/
  org : String
  /-- Signature, holder, challenge, claims and eligibility checks for this row. -/
  proofOK : Bool

/-- The three rows must identify three different participants and institutions. -/
def verify (checked : Option (List String)) (cast : List String) (rows : List Row) :
    VerificationResult :=
  match checked with
  | none => violation
  | some orgs =>
    if cast.length = 3 ∧ rows.length = 3 ∧ (rows.map Row.key).Nodup ∧
        (rows.map Row.org).Nodup ∧
        rows.all (fun r => cast.contains r.key && orgs.contains r.org && r.proofOK)
    then valid else violation

/-- Rephrasing the executable row checks as coverage of the entire cast. -/
theorem coverage (checked : Option (List String)) (cast : List String) (rows : List Row)
    (ok : verify checked cast rows = valid) : (rows.map Row.key).Perm cast := by
  cases checked with
  | none => simp [verify] at ok
  | some orgs =>
    simp [verify, List.all_eq_true] at ok
    obtain ⟨nc, nr, distinct, _, every⟩ := ok
    have inside : rows.map Row.key ⊆ cast := by
      intro key member
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
      exact (every r hr).1
    obtain ⟨chosen, perm, sub⟩ := List.subperm_of_subset distinct inside
    have size := perm.length_eq
    simp [nr] at size
    rw [sub.eq_of_length (by omega)] at perm
    exact perm.symm

/-- A successful admission implies a static policy check and a bijection to the cast. -/
theorem admission (checked : Option (List String)) (cast : List String) (rows : List Row)
    (ordinary : VerificationResult)
    (ok : WitnessGate.admit ordinary
      (fun rs => Entries.verdict .verify (verify checked cast rs)) (.guarded rows) = valid) :
    ordinary = valid ∧ checked.isSome = true ∧ (rows.map Row.key).Perm cast := by
  rw [WitnessGate.guarded_iff] at ok
  simp [Entries.verdict] at ok
  refine ⟨ok.1, ?_, coverage _ _ _ ok.2⟩
  cases checked <;> simp_all [verify]

end CBCL.Witness.CastCredential
