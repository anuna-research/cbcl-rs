/-!
# Shortest-path computation profile

This is the mathematical core of the Rust route-certificate-v1 checker.
Vertices, edge indices and costs have passed the nonnegative integer checks.
The executable checker follows indices. Optimality quantifies over *all*
walks in the graph, including repeated edges, loops and longer alternatives.
-/
set_option autoImplicit false
namespace CBCL.RouteCertificate

/-- A directed edge with a nonnegative cost. -/
structure Edge where
  /-- Source vertex. -/
  src : Nat
  /-- Destination vertex. -/
  dst : Nat
  /-- Weight of the edge. -/
  cost : Nat
  deriving DecidableEq

/-- Mathematical reachability with the total cost of the walk. -/
inductive Walk (graph : List Edge) : Nat → Nat → Nat → Prop where
  /-- Stopping costs nothing. -/
  | stop (v : Nat) : Walk graph v v 0
  /-- Follow any edge of this graph, then continue at its destination. -/
  | step {edge : Edge} {target cost : Nat} (occurs : edge ∈ graph)
      (rest : Walk graph edge.dst target cost) :
      Walk graph edge.src target (edge.cost + cost)

/-- The selected route must attain the cost and every competitor must cost at least as much. -/
def Optimal (graph : List Edge) (source target cost : Nat) : Prop :=
  Walk graph source target cost ∧ ∀ other, Walk graph source target other → cost ≤ other

/-- The running cost and current vertex correspond to the two Rust accumulators. -/
def follow (graph : List Edge) (target : Nat) : List Nat → Nat → Nat → Option Nat
  | [], current, total => if current = target then some total else none
  | i :: rest, current, total => do
    let edge ← graph[i]?
    if edge.src = current then follow graph target rest edge.dst (total + edge.cost)
    else none

/-- Decode a witness label on the finite vertex set. Endpoints are checked
before the label inequalities are used. -/
def label (labels : List Nat) (v : Nat) : Nat := labels[v]?.getD 0

/-- The label increase is bounded by the cost for every edge in the input. -/
def feasible (labels : List Nat) (edge : Edge) : Bool :=
  decide (edge.src < labels.length ∧ edge.dst < labels.length ∧
    label labels edge.dst ≤ label labels edge.src + edge.cost)

/-- The typed receipt checker, after matching the proposal challenge and
decoding the schema. The route runs from vertex 0 to vertex n-1. -/
def check (n : Nat) (graph : List Edge) (output : Nat) (path labels : List Nat) : Bool :=
  decide (2 ≤ n ∧ n < 256 ∧ labels.length = n ∧ path.length < n ∧
    label labels 0 = 0 ∧ label labels (n-1) = output) &&
  graph.all (feasible labels) &&
  decide (follow graph (n-1) path 0 0 = some output)

/-- Successful execution constructs a genuine walk using only the given edges. -/
theorem follow_sound (graph : List Edge) (target : Nat) (path : List Nat)
    (current total output : Nat) (h : follow graph target path current total = some output) :
    ∃ cost, Walk graph current target cost ∧ total + cost = output := by
  induction path generalizing current total with
  | nil =>
    simp only [follow] at h
    split at h
    · rename_i reached
      subst current
      exact ⟨0, .stop _, by simpa using h⟩
    · contradiction
  | cons i rest ih =>
    cases hget : graph[i]? with
    | none => simp [follow, hget] at h
    | some e =>
      by_cases connected : e.src = current
      · subst current
        have next : follow graph target rest e.dst (total + e.cost) = some output := by
          simpa [follow, hget] using h
        obtain ⟨cost, walk, sum⟩ := ih _ _ next
        exact ⟨e.cost + cost, .step (List.mem_of_getElem? hget) walk, by omega⟩
      · simp [follow, hget, connected] at h

/-- Feasible labels bound the cost of *every* walk, by induction on its edges. -/
theorem lower_bound {graph : List Edge} {labels : List Nat}
    (ok : graph.all (feasible labels) = true) {source target cost : Nat}
    (walk : Walk graph source target cost) :
    label labels target ≤ label labels source + cost := by
  induction walk with
  | stop => simp
  | step occurs _ ih =>
    have h := List.all_eq_true.mp ok _ occurs
    simp only [feasible, decide_eq_true_eq] at h
    omega

/-- Soundness of the checker for arbitrary graphs and certificate lengths. -/
theorem check_sound {n output : Nat} {graph : List Edge} {path labels : List Nat}
    (accepted : check n graph output path labels = true) : Optimal graph 0 (n-1) output := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨_, _, _, _, start, finish⟩, edges⟩, pathOk⟩ := accepted
  obtain ⟨cost, walk, sum⟩ := follow_sound _ _ _ _ _ _ pathOk
  have same : cost = output := by simpa using sum
  subst cost
  refine ⟨walk, fun other competitor => ?_⟩
  have bound := lower_bound edges competitor
  omega

/-- Two accepted proofs of a given problem must agree on its answer. -/
theorem output_unique {n x y : Nat} {graph : List Edge} {p q a b : List Nat}
    (left : check n graph x p a = true) (right : check n graph y q b = true) : x = y :=
  Nat.le_antisymm ((check_sound left).2 _ (check_sound right).1)
    ((check_sound right).2 _ (check_sound left).1)

/-- The Rust demonstration accepts this exact graph and certificate. -/
theorem example_valid :
    check 3 [⟨0,1,4⟩,⟨1,2,5⟩,⟨0,2,12⟩] 9 [0,1] [0,4,9] = true := by decide

/-- A cheaper, unselected edge defeats every certificate for the old answer. -/
theorem cheaper_edge_rejected (path labels : List Nat) :
    check 3 [⟨0,1,4⟩,⟨1,2,5⟩,⟨0,2,6⟩] 9 path labels = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have impossible := (check_sound h).2 6
    (.step (edge := ⟨0,2,6⟩) (by simp) (.stop 2))
  exact (by decide : ¬ 9 ≤ 6) impossible

end CBCL.RouteCertificate
