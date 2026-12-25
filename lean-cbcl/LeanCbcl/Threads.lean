import LeanCbcl.Witness

/-!
# Verification across sealed threads

Vertices are the reachable authenticated roots, including one pending leaf
for each unavailable address. Local verdicts include dialect checks, signatures
and witness obligations. An edge points to a required proof, never to mere data
such as a proposed transaction's digest. The definition also applies to the
combined graph of required structural, causal and evidential dependencies.

The specification uses accessibility, independent of any execution order. The
implementation model uses the two vectors of cbcl-witness/src/threads/graph.rs.
-/
set_option autoImplicit false
namespace CBCL.Threads
open VerificationResult

/-- A finite indexed obligation graph. Multiple edges and sharing are allowed. -/
structure Graph (n : Nat) where
  /-- Result of checking the vertex itself. -/
  check : Fin n → VerificationResult
  /-- Indices required by each vertex. -/
  deps : Fin n → List (Fin n)

variable {n : Nat} (g : Graph n)

/-- The prerequisite is the smaller argument of the well-founded relation. -/
def Needs (child parent : Fin n) : Prop := child ∈ g.deps parent

/-- A nonempty directed path. -/
inductive Path : Fin n → Fin n → Prop
  | direct {i j} : Needs g j i → Path i j
  | step {i j k} : Needs g j i → Path j k → Path i k

/-- Includes the initial vertex. -/
def Reach (i j : Fin n) : Prop := i = j ∨ Path g i j

/-- Strong checking requires positive support. Weak checking allows missing data. -/
def Pass (strong : Bool) (v : VerificationResult) : Prop :=
  if strong then v = valid else v ≠ violation

/-- Every required dependency has a finite justification, and all local
checks meet the requested standard. -/
def Justified (strong : Bool) (i : Fin n) : Prop :=
  Acc (Needs g) i ∧ ∀ j, Reach g i j → Pass strong (g.check j)

/-- Ordering used by Verdict::min in cbcl-core. -/
def code : VerificationResult → Nat
  | violation => 0
  | unknown => 1
  | valid => 2

/-- Native reduction compares the enum discriminants. -/
def rustMin (x y : VerificationResult) : VerificationResult :=
  if code x ≤ code y then x else y

theorem rust_min_eq (x y : VerificationResult) : rustMin x y = meet x y := by
  cases x <;> cases y <;> decide

/-- One synchronous pass. The old vector remains immutable until every row
of the new vector has been written. -/
def sweep (prev : Vector VerificationResult n) : Vector VerificationResult n :=
  Vector.ofFn fun i =>
    (g.deps i).foldl (fun v j => rustMin v prev[j.val]) (g.check i)

/-- Native bottom initialization followed by a bounded number of passes. -/
def run : Nat → Vector VerificationResult n
  | 0 => Vector.replicate n violation
  | k+1 => sweep g (run k)

/-- The Rust evaluator returns the entry at the requested root after n rounds. -/
def native (i : Fin n) : VerificationResult := (run g n)[i.val]

private theorem pass_meet (b : Bool) (v w : VerificationResult) :
    Pass b (meet v w) ↔ Pass b v ∧ Pass b w := by
  cases b <;> cases v <;> cases w <;> simp [Pass, meet]

private theorem pass_row (b : Bool) (v : Vector VerificationResult n)
    (ds : List (Fin n)) (a : VerificationResult) :
    Pass b (ds.foldl (fun x j => meet x v[j.val]) a) ↔
      Pass b a ∧ ∀ j ∈ ds, Pass b v[j.val] := by
  induction ds generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, pass_meet, and_assoc]

theorem sweep_iff (b : Bool) (k : Nat) (i : Fin n) :
    Pass b (run g (k+1))[i.val] ↔
      Pass b (g.check i) ∧ ∀ j, Needs g j i → Pass b (run g k)[j.val] := by
  simp [run,sweep,rust_min_eq,pass_row,Needs]

private theorem tail_path {i j k : Fin n} (p : Path g i j) (e : Needs g k j) :
    Path g i k := by
  induction p with
  | direct a => exact .step a (.direct e)
  | step a _ ih => exact .step a (ih e)

theorem no_return {i : Fin n} (h : Acc (Needs g) i) : ¬Path g i i := by
  induction h with
  | intro x _ ih =>
    intro p
    cases p with
    | direct e => exact ih _ e (.direct e)
    | step e q => exact ih _ e (tail_path g q e)

private theorem prepend {i j k : Fin n} (e : Needs g j i) (p : Reach g j k) :
    Path g i k := by
  rcases p with rfl | q
  · exact .direct e
  · exact .step e q

theorem sound (b : Bool) (k : Nat) (i : Fin n)
    (h : Pass b (run g k)[i.val]) : Justified g b i := by
  induction k generalizing i with
  | zero => cases b <;> simp [Pass,run] at h
  | succ k ih =>
    obtain ⟨here,all⟩ := (sweep_iff g b k i).mp h
    have child := fun j e => ih j (all j e)
    refine ⟨.intro i (fun j e => (child j e).1), ?_⟩
    intro j hj
    rcases hj with rfl | path
    · exact here
    cases path with
    | direct e => exact (child _ e).2 _ (.inl rfl)
    | step e q => exact (child _ e).2 _ (.inr q)

-- Remove the current vertex from a finite cover. No child can reach it
-- again. This argument needs neither unique paths nor an acyclic store.
private theorem sufficient (b : Bool) (k : Nat) (i : Fin n)
    (ok : Justified g b i) (pool : List (Fin n)) (size : pool.length ≤ k)
    (cover : ∀ j, Reach g i j → j ∈ pool) : Pass b (run g k)[i.val] := by
  induction k generalizing i pool with
  | zero =>
    have mem := cover i (.inl rfl)
    cases pool <;> simp_all
  | succ k ih =>
    apply (sweep_iff g b k i).mpr
    refine ⟨ok.2 i (.inl rfl), ?_⟩
    intro j e
    have sub : Justified g b j :=
      ⟨ok.1.inv e, fun m p => ok.2 m (.inr (prepend g e p))⟩
    apply ih j sub (pool.erase i)
    · rw [List.length_erase_of_mem (cover i (.inl rfl))]
      omega
    · intro m p
      have q := prepend g e p
      have ne : m ≠ i := by
        intro eq
        subst m
        exact no_return g ok.1 q
      exact (List.mem_erase_of_ne ne).mpr (cover m (.inr q))

/-- Equivalence for both acceptance and non-rejection on every finite graph. -/
theorem native_iff (b : Bool) (i : Fin n) :
    Pass b (native g i) ↔ Justified g b i := by
  refine ⟨sound g b n i, fun h => ?_⟩
  exact sufficient g b n i h (List.finRange n) (by simp) (fun j _ => List.mem_finRange j)

theorem valid_iff (i : Fin n) : native g i = valid ↔
    Acc (Needs g) i ∧ ∀ j, Reach g i j → g.check j = valid :=
  native_iff g true i

theorem invalid_iff (i : Fin n) : native g i = violation ↔ ¬ Justified g false i := by
  rw [← native_iff]
  simp [Pass]

theorem unknown_iff (i : Fin n) : native g i = unknown ↔
    Justified g false i ∧ ¬Justified g true i := by
  rw [← native_iff, ← native_iff]
  cases native g i <;> simp [Pass]

theorem cycle_rejected {i : Fin n} (p : Path g i i) : native g i = violation := by
  exact (invalid_iff g i).mpr fun h => no_return g h.1 p

/-- Each accepted local act has its admission index. Causal predecessors
have smaller indices in the same thread. A witness can read an admitted
act in a directly bound thread, with no ordering between the two indices. -/
inductive Dependency : (Fin n × Nat) → (Fin n × Nat) → Prop
  | causal {i a b} : a < b → Dependency (i,a) (i,b)
  | thread {i j a b} : Needs g j i → Dependency (j,a) (i,b)

private theorem mixed {i : Fin n} (ok : Acc (Needs g) i) (r : Nat) :
    Acc (Dependency g) (i,r) := by
  induction ok generalizing r with
  | intro i _ threads =>
    induction r using Nat.strongRecOn with
    | ind r earlier =>
      apply Acc.intro
      intro child e
      cases e with
      | causal lt => exact earlier _ lt
      | thread edge => exact threads _ edge _

/-- Cross-thread evidence may refer to arbitrarily deep local histories.
No chain composed of such reads and local predecessors can be circular. -/
theorem well_founded_acts {i : Fin n} (ok : native g i = valid) (r : Nat) :
    Acc (Dependency g) (i,r) :=
  mixed g ((valid_iff g i).mp ok).1 r

/-- A child of an accepted thread can independently replay its own proof. -/
theorem child_valid {i j : Fin n} (ok : native g i = valid) (e : Needs g j i) :
    native g j = valid := by
  obtain ⟨a,h⟩ := (valid_iff g i).mp ok
  exact (valid_iff g j).mpr ⟨a.inv e,fun k p => h k (.inr (prepend g e p))⟩

/-- Missing source evidence anywhere in the reachable graph blocks acceptance. -/
theorem missing_blocks {i j : Fin n} (p : Reach g i j) (missing : g.check j = unknown) :
    native g i ≠ valid := by
  intro ok
  have v := ((valid_iff g i).mp ok).2 j p
  simp [missing] at v

/-- A cycle anywhere in the reachable proof graph, including a branch of a
diamond, precludes an accessible parent. -/
theorem reachable_cycle {i j : Fin n} (p : Reach g i j) (loopAt : Path g j j) :
    native g i = violation := by
  apply (invalid_iff g i).mpr
  intro h
  apply no_return g _ loopAt
  have a := h.1
  clear h loopAt
  rcases p with rfl | path
  · exact a
  induction path with
  | direct e => exact a.inv e
  | step e _ ih => exact ih (a.inv e)

/-- Identity of an admitted historical set. The address commits to the act
cut, including the signer and role root. -/
structure Projection where
  /-- Sealed source address. -/
  root : String
  /-- Installed source type. -/
  dialect : String
  /-- Set-valued source projection. -/
  field : String
  /-- Digest of the exact projection. -/
  pin : String
  deriving DecidableEq

/-- Selection at the immutable evidence boundary. -/
def read (requested : Projection) (lookup : String → Option Projection) : VerificationResult :=
  match lookup requested.pin with
  | none => unknown
  | some supplied => if supplied = requested then valid else violation

theorem read_iff (p : Projection) (lookup : String → Option Projection) :
    read p lookup = valid ↔ lookup p.pin = some p := by
  unfold read
  cases lookup p.pin <;> simp

/-- Replay is independent of other delivered projections, even when a
different cut has the same member set. -/
theorem read_stable (p : Projection) {s t : String → Option Projection}
    (grows : ∀ x v, s x = some v → t x = some v) (h : read p s = valid) :
    read p t = valid :=
  (read_iff p t).mpr (grows _ _ ((read_iff p s).mp h))

end CBCL.Threads
