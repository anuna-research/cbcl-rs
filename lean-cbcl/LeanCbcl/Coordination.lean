import LeanCbcl.Witness
import LeanCbcl.BoundedCounter
import LeanCbcl.R6DCFLPreservation

/-!
# Minimum observations for a positive structural gate

A world lists the available, successful input slots. Local tests are
observable at zero cost. Other slots denote distinct declared sources.
The compiler identifies equal sources before assigning the slot indices.
Independence of the slots is a deliberate abstraction. Correlations inside
a guest, feasibility of the worlds, parser correctness, and the network
cost of obtaining a slot are outside this model.
-/
set_option autoImplicit false
namespace CBCL.Coordination

/-- Branches over input slots, after binding names and folding constants. -/
inductive Gate where
  | const (pass : Bool)
  | slot (index : Nat)
  | both (left right : Gate)
  | either (left right : Gate)

/-- Semantic decision before expanding or absorbing alternatives. -/
def Holds (w : List Nat) : Gate → Prop
  | .const pass => pass = true
  | .slot i => i ∈ w
  | .both a b => Holds w a ∧ Holds w b
  | .either a b => Holds w a ∨ Holds w b

/-- Reuse the three-valued CBCL evaluator after individual leaves have
been grounded. An unknown leaf can never witness a successful branch. -/
def ground (v : Nat → VerificationResult) : Gate → Witness.Rule Unit
  | .const pass => .atom (if pass then .valid else .violation)
  | .slot i => .atom (v i)
  | .both a b => .both (ground v a) (ground v b)
  | .either a b => .either (ground v a) (ground v b)

theorem ground_valid (g : Gate) (w : List Nat) (v : Nat → VerificationResult)
    (agree : ∀ i, v i = .valid ↔ i ∈ w) :
    Witness.eval (fun _ => none) (ground v g) = .valid ↔ Holds w g := by
  induction g with
  | const b => cases b <;> simp [ground, Witness.eval, Holds]
  | slot i => exact agree i
  | both a b ia ib =>
    rw [ground, Witness.eval, Witness.meet_valid, ia, ib, Holds]
  | either a b ia ib =>
    rw [ground, Witness.eval, Witness.join_valid, ia, ib, Holds]

/-- A family of positive supports, considered extensionally as sets. -/
abbrev Rows := List (List Nat)

/-- The world supplies an entire alternative. -/
def Covers (rs : Rows) (w : List Nat) := ∃ r ∈ rs, r ⊆ w

/-- No row properly contains another. -/
def Thin (rs : Rows) := ∀ a ∈ rs, ∀ b ∈ rs, a ⊆ b → b ⊆ a

/-- Executable set inclusion. -/
def sub (a b : List Nat) : Bool := a.all (fun i => b.contains i)

private theorem sub_iff (a b : List Nat) : sub a b = true ↔ a ⊆ b := by
  simp [sub, List.subset_def]

/-- Insert a positive support unless a weaker one already suffices.
Remove any stronger supports it supersedes. -/
def insert (rs : Rows) (r : List Nat) : Rows :=
  if rs.any (fun s => sub s r) then rs
  else r :: rs.filter (fun s => !(sub r s))

theorem insert_iff (rs : Rows) (r w : List Nat) :
    Covers (insert rs r) w ↔ r ⊆ w ∨ Covers rs w := by
  unfold insert
  split
  next h =>
    obtain ⟨s, hs, le⟩ := List.any_eq_true.mp h
    exact ⟨Or.inr, fun o => o.elim (fun left => ⟨s, hs, (sub_iff _ _ |>.mp le).trans left⟩) id⟩
  next =>
    simp only [Covers, List.mem_cons, List.mem_filter, Bool.not_eq_true', exists_eq_or_imp]
    constructor
    · rintro (s | ⟨x, ⟨hx, _⟩, ok⟩)
      · exact Or.inl s
      · exact Or.inr ⟨x, hx, ok⟩
    · rintro (s | ⟨x, hx, ok⟩)
      · exact Or.inl s
      · by_cases smaller : sub r x = true
        · exact Or.inl (((sub_iff _ _).mp smaller).trans ok)
        · exact Or.inr ⟨x, ⟨hx, by simpa using smaller⟩, ok⟩

theorem insert_thin {rs : Rows} (r : List Nat) (thin : Thin rs) : Thin (insert rs r) := by
  unfold insert
  split
  · exact thin
  next h =>
    intro a ha b hb le
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact le
      · have conflict := (List.mem_filter.mp hb).2
        simp [(sub_iff _ _).mpr le] at conflict
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (h (List.any_eq_true.mpr ⟨a, (List.mem_filter.mp ha).1, (sub_iff _ _).mpr le⟩))
      · exact thin a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 le

private theorem fold_spec (rs init : Rows) (w : List Nat) (h : Thin init) :
    Thin (rs.foldl insert init) ∧
      (Covers (rs.foldl insert init) w ↔ Covers init w ∨ Covers rs w) := by
  induction rs generalizing init with
  | nil => simp [h, Covers]
  | cons r rs ih =>
    have step := ih (insert init r) (insert_thin r h)
    rw [List.foldl_cons]
    refine ⟨step.1, ?_⟩
    rw [step.2, insert_iff]
    have cons : Covers (r :: rs) w ↔ r ⊆ w ∨ Covers rs w := by simp [Covers]
    rw [cons, or_comm (a := r ⊆ w) (b := Covers init w), or_assoc]

/-- Absorb dominated branches at every step. -/
def trim (rs : Rows) : Rows := rs.foldl insert []

theorem trim_spec (rs : Rows) (w : List Nat) :
    Thin (trim rs) ∧ (Covers (trim rs) w ↔ Covers rs w) := by
  have result := fold_spec rs [] w (by simp [Thin])
  simpa [trim, Covers] using result

/-- Branch product for conjunction, union for disjunction. -/
def supports : Gate → Rows
  | .const pass => if pass then [[]] else []
  | .slot i => [[i]]
  | .both l r => trim ((supports l).flatMap fun a => (supports r).map fun b => a ++ b)
  | .either l r => trim (supports l ++ supports r)

theorem supports_thin (g : Gate) : Thin (supports g) := by
  cases g with
  | const b => cases b <;> simp [supports, Thin]
  | slot i => simp [supports, Thin]
  | both _ _ | either _ _ => exact (trim_spec _ []).1

theorem supports_iff (g : Gate) (w : List Nat) : Covers (supports g) w ↔ Holds w g := by
  induction g with
  | const b => cases b <;> simp [supports, Covers, Holds]
  | slot i => simp [supports, Covers, Holds]
  | both l r il ir =>
    rw [supports, (trim_spec _ _).2, Holds, ← il, ← ir]
    simp only [Covers, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, ok⟩
      exact ⟨⟨a, ha, (List.append_subset.mp ok).1⟩, ⟨b, hb, (List.append_subset.mp ok).2⟩⟩
    · rintro ⟨⟨a, ha, x⟩, ⟨b, hb, y⟩⟩
      exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, List.append_subset.mpr ⟨x, y⟩⟩
  | either l r il ir =>
    rw [supports, (trim_spec _ _).2, Holds, ← il, ← ir]
    simp [Covers, or_and_right, exists_or]

/-- Every reported row succeeds. Removing even one of its atoms fails. -/
theorem pivotal (g : Gate) {r : List Nat} (row : r ∈ supports g) {i : Nat} (hi : i ∈ r) :
    Holds r g ∧ ¬ Holds (r.filter (· != i)) g := by
  refine ⟨(supports_iff _ _).mp ⟨r, row, fun _ h => h⟩, ?_⟩
  intro pass
  obtain ⟨a, ha, subrow⟩ := (supports_iff _ _).mpr pass
  have le : a ⊆ r := fun _ h => (List.mem_filter.mp (subrow h)).1
  have impossible := subrow (supports_thin g a ha r row le hi)
  simp at impossible

/-- A uniform observer must give the correct result in all worlds that
agree on the observations it requests. -/
def Decides (g : Gate) (observe : Nat → Prop) :=
  ∀ u v : List Nat, (∀ i, observe i → (i ∈ u ↔ i ∈ v)) → (Holds u g ↔ Holds v g)

/-- The union of the minimal rows is the unique least complete observation
set. In particular all non-local slots in it are mandatory even if some
individual successes require fewer inputs. -/
theorem decision_iff (g : Gate) (observe : Nat → Prop) :
    Decides g observe ↔ ∀ r ∈ supports g, ∀ i ∈ r, observe i := by
  constructor
  · intro ok r hr i hi
    apply Classical.byContradiction
    intro hidden
    have same : ∀ j, observe j → (j ∈ r ↔ j ∈ r.filter (· != i)) := by
      intro j seen
      have ne : j ≠ i := fun eq => hidden (eq ▸ seen)
      simp [ne]
    exact (pivotal g hr hi).2 ((ok _ _ same).mp (pivotal g hr hi).1)
  · intro all u v same
    rw [← supports_iff, ← supports_iff]
    constructor
    · rintro ⟨r, hr, le⟩
      exact ⟨r, hr, fun i hi => (same i (all r hr i hi)).mp (le hi)⟩
    · rintro ⟨r, hr, le⟩
      exact ⟨r, hr, fun i hi => (same i (all r hr i hi)).mpr (le hi)⟩

/-- The second Boolean threshold on the three-valued verdict chain. -/
theorem ground_possible (g : Gate) (w : List Nat) (v : Nat → VerificationResult)
    (agree : ∀ i, v i ≠ .violation ↔ i ∈ w) :
    Witness.eval (fun _ => none) (ground v g) ≠ .violation ↔ Holds w g := by
  induction g with
  | const b => cases b <;> simp [ground, Witness.eval, Holds]
  | slot i => exact agree i
  | both a b ia ib =>
    simp only [ground, Witness.eval, ne_eq, Witness.meet_invalid, not_or, Holds]
    exact and_congr ia ib
  | either a b ia ib =>
    rw [Holds, ← ia, ← ib]
    simp only [ground, Witness.eval, ne_eq, Witness.join_invalid]
    exact Classical.not_and_iff_not_or_not

/-- A finite assignment. Positive atoms are valid, other pending atoms are
unknown. Give unlisted atoms the negative verdict. -/
def assign (positive pending : List Nat) (i : Nat) : VerificationResult :=
  if i ∈ positive then .valid else if i ∈ pending then .unknown else .violation

/-- Exact three-valued observation, including agreement on pending. -/
def DecidesVerdict (g : Gate) (observe : Nat → Prop) :=
  ∀ u p v q : List Nat, (∀ i, observe i → assign u p i = assign v q i) →
    Witness.eval (fun _ => none) (ground (assign u p) g) =
      Witness.eval (fun _ => none) (ground (assign v q) g)

private theorem pos (u p : List Nat) (i : Nat) : assign u p i = .valid ↔ i ∈ u := by
  unfold assign
  split <;> simp_all
  split <;> simp

private theorem possible (u p : List Nat) (i : Nat) :
    assign u p i ≠ .violation ↔ i ∈ u ++ p := by
  by_cases h : i ∈ u <;> by_cases k : i ∈ p <;> simp [assign, h, k]

/-- A complete observation set for acceptance is also necessary and
sufficient for the full verdict, including the distinction between a
missing input and a refuted check. -/
theorem verdict_iff (g : Gate) (observe : Nat → Prop) :
    DecidesVerdict g observe ↔ ∀ r ∈ supports g, ∀ i ∈ r, observe i := by
  rw [← decision_iff]
  constructor
  · intro decideAll u v same
    have eq := decideAll u [] v [] (by
      intro i hi
      simp [assign, same i hi])
    rw [← ground_valid _ _ _ (pos u []), ← ground_valid _ _ _ (pos v []), eq]
  · intro dec u p v q same
    have yes := dec u v (by
      intro i hi
      rw [← pos u p i, ← pos v q i, same i hi])
    have maybe := dec (u ++ p) (v ++ q) (by
      intro i hi
      rw [← possible u p i, ← possible v q i, same i hi])
    rw [← ground_valid _ _ _ (pos u p), ← ground_valid _ _ _ (pos v q)] at yes
    rw [← ground_possible _ _ _ (possible u p), ← ground_possible _ _ _ (possible v q)] at maybe
    generalize Witness.eval _ (ground (assign u p) g) = a at *
    generalize Witness.eval _ (ground (assign v q) g) = b at *
    cases a <;> cases b <;> simp_all

/-- Count each charged slot once by traversing the distinct priced inventory. -/
def charge (priced w : List Nat) : Nat := (priced.filter fun i => decide (i ∈ w)).length

theorem charge_mono (priced : List Nat) {a b : List Nat} (le : a ⊆ b) :
    charge priced a ≤ charge priced b := by
  unfold charge
  induction priced with
  | nil => simp
  | cons i rest ih =>
    by_cases h : i ∈ a
    · simp [h, le h, ih]
    · by_cases t : i ∈ b <;> simp [h, t] <;> omega

/-- Exact cost of the cheapest successful alternative. -/
def cheapest (g : Gate) (priced : List Nat) : Option Nat :=
  ((supports g).map (charge priced)).min?

theorem cheapest_iff (g : Gate) (priced : List Nat) (k : Nat) :
    cheapest g priced = some k ↔
      (∃ w, Holds w g ∧ charge priced w = k) ∧
      ∀ w, Holds w g → k ≤ charge priced w := by
  simp only [cheapest, List.min?_eq_some_iff, List.mem_map]
  constructor
  · rintro ⟨⟨r, hr, eq⟩, least⟩
    refine ⟨⟨r, (supports_iff _ _).mp ⟨r, hr, fun _ h => h⟩, eq⟩, ?_⟩
    intro w yes
    obtain ⟨s, hs, subrow⟩ := (supports_iff _ _).mpr yes
    exact Nat.le_trans (least _ ⟨s, hs, rfl⟩) (charge_mono priced subrow)
  · rintro ⟨⟨w, yes, eq⟩, least⟩
    obtain ⟨r, hr, subrow⟩ := (supports_iff _ _).mpr yes
    have lower (s : List Nat) (hs : s ∈ supports g) :=
      least s ((supports_iff _ _).mp ⟨s, hs, fun _ h => h⟩)
    refine ⟨⟨r, hr, Nat.le_antisymm (by rw [← eq]; exact charge_mono priced subrow) (lower r hr)⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact lower s hs

/-- None means even the world containing all inputs cannot succeed. -/
theorem impossible_iff (g : Gate) (priced : List Nat) :
    cheapest g priced = none ↔ ∀ w, ¬ Holds w g := by
  simp only [cheapest, List.min?_eq_none_iff, List.map_eq_nil_iff]
  constructor
  · intro no w yes
    obtain ⟨_, h, _⟩ := (supports_iff _ _).mpr yes
    simp [no] at h
  · intro no
    cases eq : supports g with
    | nil => rfl
    | cons r rest =>
      have member : r ∈ supports g := by rw [eq]; simp
      exact False.elim (no r ((supports_iff _ _).mp ⟨r, member, fun _ h => h⟩))

open CBCL.R6DCFLPreservation

/-- Direct predecessor types, following the production verifier's
single-citation pool and its first-declared fan-in. No cast counts here. -/
def directRows (ps : List PredClause) : List (List String) :=
  (if ps.isEmpty then [[]] else []) ++
  ((pooledNames ps).map fun s => if s = "begin" then [] else [s]) ++ (fanInDecls ps).take 1

private theorem choice_iff (names seen : List String) :
    (∃ r ∈ (names.map fun s => if s = "begin" then [] else [s]), r ⊆ seen) ↔
      "begin" ∈ names ∨ ∃ s ∈ names, s ∈ seen := by
  constructor
  · rintro ⟨r, hr, ok⟩
    obtain ⟨s, h, rfl⟩ := List.mem_map.mp hr
    split at ok
    next eq => exact Or.inl (eq ▸ h)
    next => exact Or.inr ⟨s, h, ok (by simp)⟩
  · rintro (h | ⟨s, h, hs⟩)
    · exact ⟨[], List.mem_map.mpr ⟨"begin", h, by simp⟩, by simp⟩
    · exact ⟨_, List.mem_map.mpr ⟨s, h, rfl⟩, by split <;> simp [hs]⟩

/-- The rows capture exactly the direct type-level enabling condition of
the CBCL role protocol. Extra stored types are harmless. -/
theorem directRows_iff (ps : List PredClause) (seen : List String) :
    (∃ r ∈ directRows ps, r ⊆ seen) ↔ justified ps (seen.contains ·) = true := by
  unfold directRows justified
  simp only [List.mem_append, or_and_right, exists_or]
  rw [choice_iff]
  cases fanInDecls ps <;> cases ps.isEmpty <;>
    simp [List.subset_def, or_assoc]

/-- Count direct predecessor types per expanded step. -/
def minimumTypes (ps : List PredClause) : Option Nat :=
  ((directRows ps).map List.length).min?

/-- A minimum is attained and no smaller type inventory suffices.
Fan-in clauses are sets in Rust, so each direct row has distinct names.
Extra per-occupant obligations are separate from this type count. -/
theorem minimumTypes_iff (ps : List PredClause) (k : Nat)
    (distinct : ∀ r ∈ directRows ps, r.Nodup) :
    minimumTypes ps = some k ↔
      (∃ w : List String, justified ps (w.contains ·) = true ∧ w.length = k) ∧
      ∀ w : List String, justified ps (w.contains ·) = true → k ≤ w.length := by
  simp only [minimumTypes, List.min?_eq_some_iff, List.mem_map]
  have ok (r) (hr : r ∈ directRows ps) := (directRows_iff ps r).mp ⟨r, hr, fun _ h => h⟩
  constructor
  · rintro ⟨⟨r, hr, eq⟩, least⟩
    refine ⟨⟨r, ok r hr, eq⟩, ?_⟩
    intro w yes
    obtain ⟨s, hs, subrow⟩ := (directRows_iff _ _).mpr yes
    exact Nat.le_trans (least _ ⟨s, hs, rfl⟩) (List.subperm_of_subset (distinct s hs) subrow).length_le
  · rintro ⟨⟨w, yes, eq⟩, least⟩
    obtain ⟨r, hr, subrow⟩ := (directRows_iff _ _).mpr yes
    have bound := (List.subperm_of_subset (distinct r hr) subrow).length_le
    refine ⟨⟨r, hr, Nat.le_antisymm (eq ▸ bound) (least _ (ok r hr))⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact least s (ok s hs)

/-- The two certificates use disjoint regions of sizes shared, leftOnly,
and rightOnly. More shared voters than faults guarantees honest overlap.
This counts signers only. Honest voters must refuse incompatible decisions. -/
def honestOverlap (n f q : Nat) : Prop :=
  ∀ shared leftOnly rightOnly : Nat, shared + leftOnly + rightOnly ≤ n →
    q ≤ shared + leftOnly → q ≤ shared + rightOnly → f < shared

/-- For the CBCL quorum-budget committee size, the threshold is tight in
this model. At q ≤ 2f one can put all f faulty members in the overlap
and use two disjoint groups of f honest members, leaving one idle. -/
theorem quorum_iff (f q : Nat) :
    honestOverlap (3*f+1) f q ↔ 2*f+1 ≤ q := by
  constructor
  · intro safe
    apply Classical.byContradiction
    intro small
    have bad := safe f f f (by omega) (by omega) (by omega)
    omega
  · intro large shared leftOnly rightOnly bound left right
    omega

/-- Requiring attainability even if f members abstain fixes a unique
uniform threshold. This says nothing about obtaining the votes on time. -/
theorem unique_threshold (f q : Nat) :
    honestOverlap (3*f+1) f q ∧ q ≤ (3*f+1) - f ↔ q = 2*f+1 := by
  rw [quorum_iff]
  omega

/-- A settled CBCL witness on immutable evidence needs no more observations
for that same grounded rule, even when other evidence is still in flight. -/
theorem settled {α : Type} (s : Witness.Store α) (r : Witness.Rule α)
    (done : Witness.eval s r ≠ VerificationResult.unknown)
    (worlds : List (Witness.Store α)) (extendsAll : ∀ t ∈ worlds, Witness.Extends s t) :
    ∃ verdict, ∀ t ∈ worlds, Witness.eval t r = verdict := by
  refine ⟨Witness.eval s r, ?_⟩
  intro t ht
  exact Witness.terminal_stable (extendsAll t ht) r done

/-- Two isolated writers must honour all locally permitted batches up to
their respective caps. Rights are fixed, with no credits or transfers.
Each writer enforces its cap durably across all its own operations. -/
def safeBatches (b : BoundedCounter.Budget) (left right : Nat) : Prop :=
  ∀ x y, x ≤ left → y ≤ right → x + y ≤ b.rights

/-- The sum test is both necessary and sufficient. If it fails, the two
maximal allowed batches themselves exhibit the conflicting execution. -/
theorem split_iff (b : BoundedCounter.Budget) (left right : Nat) :
    safeBatches b left right ↔ left + right ≤ b.rights := by
  constructor
  · exact fun h => h left right (Nat.le_refl _) (Nat.le_refl _)
  · intro h x y hx hy
    omega

/-- For a positive shared budget there is no single safe split that
dominates every other safe split in local availability. -/
theorem no_greatest_split (b : BoundedCounter.Budget) (pos : 0 < b.rights) :
    ¬ ∃ l r, safeBatches b l r ∧
      ∀ x y, safeBatches b x y → x ≤ l ∧ y ≤ r := by
  rintro ⟨l,r,safe,best⟩
  have total := (split_iff b l r).mp safe
  have h₁ := (best b.rights 0 ((split_iff b _ _).mpr (by omega))).1
  have h₂ := (best 0 b.rights ((split_iff b _ _).mpr (by omega))).2
  omega

end CBCL.Coordination
