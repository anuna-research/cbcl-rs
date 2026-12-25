import LeanCbcl.SpindleBindings

/-!
# Typed entry points of a pinned language

At the decoded boundary, tooling cannot receive a live request. Only verification
returns an admission result. For Spindle, a well-shaped act that verifies must
pass the static slot checks. Static success does not grant permission.
-/
set_option autoImplicit false
namespace CBCL.Witness.Entries
open Spindle Language VerificationResult

/-- The available help topics in a selected package. -/
abbrev Catalogue := List (String × String)

/-- The language has already been selected by name and exact pin. -/
def describe (topics : Catalogue) (topic : Option String) : Catalogue :=
  match topic with
  | none => topics
  | some t => topics.filter (fun row => row.1 == t)

theorem describe_iff (topics : Catalogue) (t : String) (row : String × String) :
    row ∈ describe topics (some t) ↔ row ∈ topics ∧ row.1 = t := by
  simp [describe]

/-- The target and its known field representations. Number has three
representations, list has none. Multiple constraints are conjunctive. -/
structure Definition where
  /-- True for an act, false for cast. -/
  act : Bool
  /-- Each row describes one known field constraint. -/
  fields : List (String × List Kind)

/-- Scope and type agreement of a decoded act with its dialect. -/
structure Conforms (d : Definition) (c : Context) : Prop where
  /-- The same target is selected for both entry points. -/
  scope : c.act = d.act
  /-- Typed fields satisfy each applicable shape constraint. -/
  shapes : ∀ row ∈ d.fields, ∀ v, field c row.1 = some v → kind v ∈ row.2

/-- An untyped slot still requires a possible scalar representation. -/
def compatible (ty : SortTag) (ks : List Kind) : Bool :=
  ks.any fun k => ty.isNone || ty == some k

/-- Resolve names exactly as at run time. Unconstrained fields are deferred. -/
def checkSlot (d : Definition) (x : Slot) : Bool :=
  match source d.act x.1 with
  | none => false
  | some .signer | some .recipient => compatible x.2 [.symbol]
  | some .thread => compatible x.2 [.text]
  | some (.field key) =>
    d.fields.all fun row => row.1 != key || compatible x.2 row.2

/-- Static checking after policy parsing and sort unification. -/
def preflight (d : Definition) (slots : List Slot) : Bool := slots.all (checkSlot d)

private theorem compatible_of_kind {ty : SortTag} {ks : List Kind} {v : Value}
    (h : ty = none ∨ ty = some (kind v)) (member : kind v ∈ ks) :
    compatible ty ks = true := by
  apply List.any_eq_true.mpr
  exact ⟨kind v, member, by rcases h with h|h <;> simp [h]⟩

theorem supplied_slot_checks {d : Definition} {c : Context} {x : Slot} {v : Value}
    (ok : Conforms d c) (s : Supplies c x v) : checkSlot d x = true := by
  obtain ⟨readValue, _, ty⟩ := s
  unfold Spindle.read at readValue
  rw [ok.scope] at readValue
  unfold checkSlot
  cases h : source d.act x.1 with
  | none => simp [h] at readValue
  | some src =>
    rw [h] at readValue
    cases src with
    | signer | recipient | thread =>
      apply compatible_of_kind ty
      simp at readValue
      first
      | subst v; simp [kind]
      | obtain ⟨_, _, rfl⟩ := readValue; simp [kind]
    | field key =>
      apply List.all_eq_true.mpr
      intro row member
      by_cases same : row.1 = key
      · have r := ok.shapes row member v (by simpa [same] using readValue)
        simp [same, compatible_of_kind ty r]
      · simp [same]

theorem grounded_checks {d : Definition} {c : Context} {xs : List Slot} {vs : List Value}
    (ok : Conforms d c) (supplied : List.Forall₂ (Supplies c) xs vs) :
    preflight d xs = true := by
  induction supplied with
  | nil => rfl
  | cons h _ ih => unfold preflight at *; simp [supplied_slot_checks ok h, ih]

/-- The three call signatures select different contexts and result types.
A diagnostic is represented by false, and a missing topic by an empty list. -/
inductive Entry where
  | describe | check | verify

/-- Only verify has access to an authenticated request. -/
def Input : Entry → Type
  | .describe => Catalogue × Option String
  | .check => Definition × List Slot
  | .verify => Context × List Slot × (List Value → List Observation)

/-- A successful static check cannot have the type of a verdict. -/
def Output : Entry → Type
  | .describe => Catalogue
  | .check => Bool
  | .verify => VerificationResult

/-- Run the decoded call after selecting its package and parsing the policy. -/
def call : (e : Entry) → Input e → Output e
  | .describe, (topics, topic) => describe topics topic
  | .check, (d, xs) => preflight d xs
  | .verify, (c, xs, engine) => Spindle.check c xs engine

/-- The only observation admitted by the protocol. -/
def verdict : (e : Entry) → Output e → Option VerificationResult
  | .verify, v => some v
  | .describe, _ | .check, _ => none

theorem only_verify (e : Entry) (out : Output e) :
    (verdict e out).isSome = true ↔ e = .verify := by cases e <;> simp [verdict]

theorem valid_requires_check (d : Definition) (c : Context) (xs : List Slot)
    (engine : List Value → List Observation) (ok : Conforms d c)
    (v : call .verify (c, xs, engine) = valid) :
    call .check (d, xs) = true := by
  obtain ⟨_, supplied, _⟩ := (check_iff c xs engine).mp v
  exact grounded_checks ok supplied

theorem static_success_is_insufficient (c : Context) :
    call .check (⟨false, []⟩, []) = true ∧
    call .verify (c, [], fun _ => []) = unknown ∧
    call .verify (c, [], fun _ => [.opposed]) = violation := ⟨rfl, rfl, rfl⟩

end CBCL.Witness.Entries
