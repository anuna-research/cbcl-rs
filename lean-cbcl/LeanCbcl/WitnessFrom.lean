import LeanCbcl.WitnessLanguage
import LeanCbcl.Threads

/-!
# Shared source bindings for verification languages

The installed dialect has unique local names. Selectors have been grounded
using the signed act and the sealed root. The native scan below represents
the ordered map of local names by its sorted association list. Values are
opaque to CBCL and can include a column type even when there are no rows.
-/
set_option autoImplicit false
namespace CBCL.Witness.From
open VerificationResult
variable {α : Type}

/-- Resolution either yields the original value, waits for evidence or
reports an error that subsequent delivery cannot repair. -/
inductive Read (α : Type) where
  | supplied (value : α)
  | missing
  | invalid
  deriving DecidableEq, Repr

/-- A static set, a named snapshot, a bound projection or a bad dynamic pin. -/
inductive Selector (α : Type) where
  | literal (value : α)
  | pinned (pin : String)
  | thread (requested : Threads.Projection)
  | malformed

/-- A dynamic selector reads an authenticated act field. The native
digest recognizer is a parameter at this boundary. -/
def dynamic (p : Proposal) (check : String → Bool) (root dialect field key : String) :
    Selector α :=
  match select (project p) (some key) with
  | some (.atom (.str pin)) =>
      if check pin then .thread ⟨root,dialect,field,pin⟩ else .malformed
  | _ => .malformed

theorem no_evidence_cut (p : Proposal) (check : String → Bool) (r d f : String) :
    dynamic (α := α) p check r d f "witness" = .malformed := by
  simp [dynamic,evidence_hidden]

theorem no_reserved_cut (p : Proposal) (check : String → Bool) (r d f k : String)
    (h : Keywords.application k = false) :
    dynamic (α := α) p check r d f k = .malformed := by
  simp [dynamic,reserved_hidden _ _ h]

theorem no_routing_cut (p : Proposal) (check : String → Bool) (r d f k : String)
    (routing : k ∈ Keywords.routingKeys) :
    dynamic (α := α) p check r d f k = .malformed := by
  apply no_reserved_cut
  exact Bool.eq_false_iff.mpr (fun allowed => ((Keywords.application_iff k).mp allowed).2.2.2.1 routing)

/-- A raw snapshot can be upgraded with monitor provenance. -/
abbrev Cuts (α : Type) := Store (α × Option Threads.Projection)

/-- A digest alone suffices for a named snapshot. A bound read also checks
the root, dialect and field before exposing any values. -/
def resolve (cuts : Cuts α) : Selector α → Read α
  | .literal value => .supplied value
  | .malformed => .invalid
  | .pinned pin => match cuts pin with
    | none => .missing
    | some (v,_) => .supplied v
  | .thread p => match cuts p.pin with
    | none | some (_,none) => .missing
    | some (v,some actual) => if actual = p then .supplied v else .invalid

theorem thread_iff (cuts : Cuts α) (p : Threads.Projection) (v : α) :
    resolve cuts (.thread p) = .supplied v ↔ cuts p.pin = some (v,some p) := by
  cases h : cuts p.pin with
  | none => simp [resolve,h]
  | some pair =>
    rcases pair with ⟨a,_|q⟩ <;> simp [resolve,h] <;> grind

/-- Equivalence to the existing cross-thread provenance check. -/
theorem thread_read (cuts : Cuts α) (p : Threads.Projection) :
    (∃ v, resolve cuts (.thread p) = .supplied v) ↔
      Threads.read p (fun k => (cuts k).bind Prod.snd) = valid := by
  simp only [thread_iff, Threads.read_iff]
  cases cuts p.pin with
  | none => simp
  | some pair => rcases pair with ⟨v,_|q⟩ <;> simp

/-- One resolution result for each local name. -/
abbrev Rows (α : Type) := List (String × Read α)
/-- Complete typed environment delivered to a language. -/
abbrev Inputs (α : Type) := List (String × α)

/-- Native resolution accumulates a named map, remembers gaps and rejects
a mismatched source even when another source is unavailable. -/
def native : Rows α → Read (Inputs α)
  | [] => .supplied []
  | (_, .invalid) :: _ => .invalid
  | (_, .missing) :: rest => match native rest with
    | .invalid => .invalid
    | _ => .missing
  | (name, .supplied v) :: rest => match native rest with
    | .invalid => .invalid
    | .missing => .missing
    | .supplied vs => .supplied ((name,v) :: vs)

/-- The specification is independent of the scan. A successful binding
requires an exact typed value under every declared local name. -/
def value : String × Read α → Option (String × α)
  | (name, .supplied v) => some (name,v)
  | _ => none

theorem invalid_iff (xs : Rows α) :
    native xs = .invalid ↔ ∃ name, (name,.invalid) ∈ xs := by
  induction xs with
  | nil => simp [native]
  | cons row rest ih =>
    rcases row with ⟨k,v⟩
    cases h : native rest <;> cases v <;> simp [native,h] at * <;> grind

theorem supplied_iff (xs : Rows α) (vs : Inputs α) :
    native xs = .supplied vs ↔ xs.mapM value = some vs := by
  induction xs generalizing vs with
  | nil => simp [native]
  | cons row rest ih =>
    rcases row with ⟨k,v⟩
    cases h : native rest <;> cases v <;> cases t : rest.mapM value <;>
      simp [native,h,List.mapM_cons,value,t] <;> grind

theorem missing_iff (xs : Rows α) :
    native xs = .missing ↔ (∀ n, (n,.invalid) ∉ xs) ∧ xs.mapM value = none := by
  have clean : (∀ n, (n,.invalid) ∉ xs) ↔ native xs ≠ .invalid := by
    simp [invalid_iff]
  rw [clean]
  have exactValues := supplied_iff xs
  cases h : native xs <;> cases t : xs.mapM value <;> grind

/-- The adapter receives exactly the declared names, including multiplicity. -/
theorem names (xs : Rows α) (vs : Inputs α) (ok : native xs = .supplied vs) :
    vs.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing vs with
  | nil => simp [native] at ok; subst vs; rfl
  | cons row rest ih =>
    rcases row with ⟨k,v⟩
    cases h : native rest <;> cases v <;> simp [native,h] at ok
    subst vs
    simp [ih _ h]

/-- Exact typed membership, including the reverse direction. -/
theorem member_iff (xs : Rows α) (vs : Inputs α) (ok : native xs = .supplied vs)
    (name : String) (v : α) :
    (name,v) ∈ vs ↔ (name,.supplied v) ∈ xs := by
  induction xs generalizing vs with
  | nil => simp [native] at ok; subst vs; simp
  | cons row rest ih =>
    rcases row with ⟨k,x⟩
    cases h : native rest <;> cases x <;> simp [native,h] at ok
    subst vs
    simp [ih _ h]

/-- Lookup in the adapter's local map agrees with the signed binding. -/
theorem lookup_iff (xs : Rows α) (vs : Inputs α) (unique : (xs.map Prod.fst).Nodup)
    (ok : native xs = .supplied vs) (name : String) (v : α) :
    vs.lookup name = some v ↔ (name,.supplied v) ∈ xs := by
  rw [← member_iff xs vs ok]
  constructor
  · intro found
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
    rw [eq]
    simp
  · exact StateKeywordExtraction.lookup_member vs (by rw [names xs vs ok]; exact unique) name v

private theorem complete (xs : Rows α) :
    (∃ vs, native xs = .supplied vs) ↔ ∀ x ∈ xs, (value x).isSome := by
  induction xs with
  | nil => simp [native]
  | cons row rest ih =>
    rcases row with ⟨k,r⟩
    cases h : native rest <;> cases r <;> simp [native,h,value] at ih ⊢ <;> grind

/-- Observable lookup semantics of the native ordered map. -/
def view (xs : Rows α) : Read (String → Option α) :=
  match native xs with
  | .invalid => .invalid
  | .missing => .missing
  | .supplied vs => .supplied (fun k => vs.lookup k)

/-- With unique local names, permuting declarations changes neither
source failures nor the value seen at any name. -/
theorem order_independent {xs ys : Rows α} (perm : xs.Perm ys)
    (unique : (xs.map Prod.fst).Nodup) : view xs = view ys := by
  have unique' := (perm.map Prod.fst).nodup_iff.mp unique
  have bad : native xs = .invalid ↔ native ys = .invalid := by
    simp only [invalid_iff,perm.mem_iff]
  have ready : (∃ vs, native xs = .supplied vs) ↔ ∃ vs, native ys = .supplied vs := by
    simp only [complete,perm.mem_iff]
  unfold view
  cases hx : native xs <;> cases hy : native ys <;> simp [hx,hy] at bad ready ⊢
  funext k
  apply Option.ext
  intro v
  rw [lookup_iff xs _ unique hx, lookup_iff ys _ unique' hy, perm.mem_iff]

/-- Only complete inputs reach the selected language. -/
def dispatch (xs : Rows α) (run : Inputs α → VerificationResult) : VerificationResult :=
  match native xs with
  | .invalid => violation
  | .missing => unknown
  | .supplied vs => run vs

theorem valid_iff (xs : Rows α) (run : Inputs α → VerificationResult) :
    dispatch xs run = valid ↔ ∃ vs, xs.mapM value = some vs ∧ run vs = valid := by
  simp only [← supplied_iff]
  unfold dispatch
  cases native xs <;> simp

/-- A complete input environment can feed the existing observation engine. -/
theorem engine_iff (xs : Rows α) (run : Inputs α → List Language.Observation) :
    dispatch xs (fun vs => Language.native ((run vs).foldl Language.scan 0)) = valid ↔
      ∃ vs, xs.mapM value = some vs ∧ Language.Permitted (run vs) := by
  simp [valid_iff,Language.rust_verdict_eq,Language.verdict_iff]

/-- Delivery can add an object or attest the provenance of a raw snapshot.
It cannot replace a value or change an already attested origin. -/
def Grows (s t : Cuts α) : Prop :=
  ∀ pin v origin, s pin = some (v,origin) →
    ∃ next, t pin = some (v,next) ∧ (origin = none ∨ origin = next)

theorem resolve_stable {s t : Cuts α} (grows : Grows s t) (src : Selector α)
    (done : resolve s src ≠ .missing) : resolve t src = resolve s src := by
  cases src with
  | malformed | literal => rfl
  | pinned k =>
    cases h : s k with
    | none => simp [resolve,h] at done
    | some pair =>
      obtain ⟨v,o⟩ := pair
      obtain ⟨_,next,_⟩ := grows k v o h
      simp [resolve,h,next]
  | thread p =>
    cases h : s p.pin with
    | none => simp [resolve,h] at done
    | some pair =>
      obtain ⟨v,_|o⟩ := pair
      · simp [resolve,h] at done
      obtain ⟨q,next,same⟩ := grows p.pin v (some o) h
      have eq : some o = q := same.resolve_left (by simp)
      simp [resolve,h,next,← eq]

/-- Evaluate the shared bindings before running a language. -/
def rows (s : Cuts α) (bindings : List (String × Selector α)) : Rows α :=
  bindings.map fun (k,src) => (k,resolve s src)

theorem stable {s t : Cuts α} (grows : Grows s t) (bs : List (String × Selector α))
    (done : native (rows s bs) ≠ .missing) :
    native (rows t bs) = native (rows s bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,src⟩ := b
    have head := resolve_stable grows src
    have cons (u : Cuts α) : rows u ((k,src)::bs) = (k,resolve u src)::rows u bs := rfl
    rw [cons] at done
    rw [cons,cons]
    cases h : resolve s src with
    | invalid => rw [head (by simp [h]),h]; rfl
    | supplied v =>
      rw [head (by simp [h]),h]
      simp only [native,ih (by intro hm; simp [native,h,hm] at done)]
    | missing =>
      have bad : native (rows s bs) = .invalid := by
        cases ht : native (rows s bs) <;> simp [native,h,ht] at done ⊢
      have next := ih (by simp [bad])
      cases resolve t src <;> simp [native,next,bad]

theorem replay {s t : Cuts α} (grows : Grows s t) (bs : List (String × Selector α))
    (run : Inputs α → VerificationResult) (done : dispatch (rows s bs) run ≠ unknown) :
    dispatch (rows t bs) run = dispatch (rows s bs) run := by
  have complete : native (rows s bs) ≠ .missing := by
    intro missing
    simp [dispatch,missing] at done
  simp [dispatch,stable grows bs complete]

end CBCL.Witness.From
