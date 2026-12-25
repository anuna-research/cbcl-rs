import LeanCbcl.WitnessEntries
import LeanCbcl.WitnessGate
import LeanCbcl.SExpr

/-!
# Same-key researcher credentials

This model starts at the authenticated envelope and decoded JOSE boundary.
Multikey and time decoding, the closed JSON schema, signature verification,
pin selection and Wasm execution are external. Instants use a common exact
integer scale. Neither the checker nor the verifier reads a local clock.
-/
set_option autoImplicit false
namespace CBCL.Witness.SameKey
open VerificationResult

/-- The package name is part of dispatch even when two names have the same pin. -/
def profile := "w3c-researcher-same-key-v1"

/-- Host-independent decoding operations used by both policy entry points. -/
structure Decoder where
  /-- Canonical Ed25519 issuer DID accepted by the decoder. -/
  issuer : String → Bool
  /-- RFC 3339 instant after offset normalisation. -/
  instant : String → Option Int

/-- The only accepted source form, in its signed order. -/
def declaration (did date : String) : List SExpr :=
  [.list [.atom (.symbol "verify"),
    .list [.atom (.symbol "issuer"), .atom (.str did)],
    .list [.atom (.symbol "at"), .atom (.str date)]]]

/-- Decode exactly one call. There is no implicit application or trailing data. -/
def parse (dec : Decoder) (name : String) (act : Bool) (xs : List SExpr) :
    Option (String × Int) :=
  match xs with
  | [.list [.atom (.symbol "verify"),
    .list [.atom (.symbol "issuer"), .atom (.str did)],
    .list [.atom (.symbol "at"), .atom (.str date)]]] =>
    if name = profile ∧ act = true ∧ dec.issuer did = true then
      (dec.instant date).map (did, ·)
    else none
  | _ => none

theorem parse_iff (dec : Decoder) (name : String) (act : Bool) (xs : List SExpr)
    (did : String) (t : Int) :
    parse dec name act xs = some (did,t) ↔
    name = profile ∧ act = true ∧ dec.issuer did = true ∧
      ∃ date, xs = declaration did date ∧ dec.instant date = some t := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i key date
      split at h
      · rename_i ok
        obtain ⟨s, decoded, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        exact ⟨ok.1, ok.2.1, ok.2.2, date, rfl, decoded⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl, rfl, issuer, date, rfl, decoded⟩
    simp [parse, declaration, issuer, decoded]

/-- A static organisation constraint must allow a string. Other fields and
unconstrained organisations impose no additional precondition. -/
def stringAllowed (d : Entries.Definition) : Bool :=
  d.fields.all fun row => row.1 != "organisation" || row.2.contains .text

/-- Static checking receives the selected dialect, without a live credential. -/
def check (dec : Decoder) (name : String) (d : Entries.Definition) (xs : List SExpr) : Bool :=
  (parse dec name d.act xs).isSome && stringAllowed d

/-- Decoded facts about one issuer-signed credential. -/
structure Credential where
  /-- Strict issuer signature check and closed schema succeeded. -/
  authenticated : Bool
  /-- Signing DID recovered from the protected key identifier. -/
  signingDID : String
  /-- Issuer claim in the payload. -/
  issuer : String
  /-- Subject DID in the payload. -/
  subject : String
  /-- Organisation in the payload. -/
  organisation : String
  /-- Affirmative accreditation in the payload. -/
  accredited : Bool
  /-- Inclusive start. -/
  start : Int
  /-- Exclusive end. -/
  finish : Int

/-- The verifier receives a projection of the signed act. -/
structure Request where
  /-- False denotes cast scope. -/
  act : Bool
  /-- Canonical multibase Ed25519 key extracted from the authenticated signer. -/
  signer : Option String
  /-- A string field on the act, absent if missing or ill-typed. -/
  organisation : Option String
  /-- A compact credential, absent on decoding failure. -/
  evidence : Option Credential

/-- The executable policy over decoded inputs, once the module is available. -/
def verify (dec : Decoder) (name : String) (xs : List SExpr) (r : Request) :
    VerificationResult :=
  match parse dec name r.act xs, r.signer, r.organisation, r.evidence with
  | some (did,t), some key, some org, some vc =>
    if vc.authenticated && vc.signingDID == vc.issuer && vc.accredited &&
       vc.subject == "did:key:" ++ key && vc.organisation == org &&
       decide (vc.start ≤ t) && decide (t < vc.finish) && vc.signingDID == did
    then valid else violation
  | _, _, _, _ => violation

/-- The credential must be authorised, current at the signed instant and
bound to this signer and this act's organisation. -/
def Eligible (r : Request) (did : String) (t : Int) : Prop :=
  ∃ key org vc, r.signer = some key ∧ r.organisation = some org ∧ r.evidence = some vc ∧
    vc.authenticated = true ∧ vc.signingDID = did ∧ vc.issuer = did ∧
    vc.subject = "did:key:" ++ key ∧ vc.organisation = org ∧ vc.accredited = true ∧
    vc.start ≤ t ∧ t < vc.finish

theorem verify_iff (dec : Decoder) (name : String) (xs : List SExpr) (r : Request) :
    verify dec name xs r = valid ↔
    ∃ did t, parse dec name r.act xs = some (did,t) ∧ Eligible r did t := by
  cases h : parse dec name r.act xs with
  | none => simp [verify, h]
  | some p =>
    obtain ⟨did, t⟩ := p
    cases hs : r.signer <;> cases ho : r.organisation <;> cases he : r.evidence <;>
      simp [verify, h, hs, ho, he, Eligible, Bool.and_eq_true] <;> grind

theorem same_key (dec : Decoder) (name : String) (xs : List SExpr) (r : Request)
    (accepted : verify dec name xs r = valid) :
    ∃ key vc, r.signer = some key ∧ r.evidence = some vc ∧ vc.subject = "did:key:" ++ key := by
  obtain ⟨_, _, _, key, _, vc, signer, _, evidence, _, _, _, subject, _⟩ :=
    (verify_iff ..).mp accepted
  exact ⟨key, vc, signer, evidence, subject⟩

theorem valid_requires_check (dec : Decoder) (name : String) (d : Entries.Definition)
    (xs : List SExpr) (r : Request) (scope : r.act = d.act)
    (conforms : ∀ row ∈ d.fields, row.1 = "organisation" →
      ∀ org, r.organisation = some org → .text ∈ row.2)
    (accepted : verify dec name xs r = valid) : check dec name d xs = true := by
  obtain ⟨_, _, policy, _, org, _, _, actual, _⟩ := (verify_iff ..).mp accepted
  simp only [check, ← scope, policy, Option.isSome_some, Bool.true_and, stringAllowed]
  apply List.all_eq_true.mpr
  intro row mem
  by_cases key : row.1 = "organisation"
  · simp [conforms row mem key org actual]
  · simp [key]

/-- No static check can establish credential possession or replace evaluation. -/
theorem no_evidence (dec : Decoder) (name : String) (xs : List SExpr) (r : Request)
    (empty : r.evidence = none) : verify dec name xs r = violation := by
  simp [verify, empty]

/-- In particular, the end of the eligibility interval is excluded. -/
theorem outside_interval (dec : Decoder) (name : String) (xs : List SExpr) (r : Request)
    (did : String) (t : Int) (vc : Credential)
    (policy : parse dec name r.act xs = some (did,t)) (given : r.evidence = some vc)
    (outside : t < vc.start ∨ vc.finish ≤ t) : verify dec name xs r ≠ valid := by
  intro accepted
  obtain ⟨_, _, parsed, _, _, _, _, _, credential, _, _, _, _, _, _, lo, hi⟩ :=
    (verify_iff ..).mp accepted
  grind

/-- Ordinary role and causal admission still apply. -/
theorem admission_iff (dec : Decoder) (name : String) (xs : List SExpr)
    (r : Request) (ordinary : VerificationResult) :
    WitnessGate.admit ordinary (fun q => Entries.verdict .verify (verify dec name xs q)) (.guarded r) = valid ↔
      ordinary = valid ∧ ∃ did t, parse dec name r.act xs = some (did,t) ∧ Eligible r did t := by
  rw [WitnessGate.guarded_iff]
  simp [Entries.verdict, verify_iff]

end CBCL.Witness.SameKey
