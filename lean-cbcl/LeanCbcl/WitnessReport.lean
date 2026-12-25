import LeanCbcl.Witness
import LeanCbcl.WitnessBudget

/-! Erasure of local explanations on the grounded witness fragment.
References model content-addressed proof objects. Source and module resolution
happen before grounding. Rendering, deduplication and display limits are local. -/
set_option autoImplicit false

namespace CBCL.Witness.Diagnostics
open VerificationResult
variable {α : Type}

/-- The operational result plus the undelivered evidence blocking a decision. -/
structure Report where
  /-- Only this component can affect admission. -/
  verdict : VerificationResult
  /-- References retained for a pending result, before display truncation. -/
  missing : List String

/-- A decisive alternative or refutation suppresses outstanding fetches. -/
def combine (op : VerificationResult → VerificationResult → VerificationResult)
    (a b : Report) : Report :=
  let v := op a.verdict b.verdict
  ⟨v, if v = unknown then a.missing ++ b.missing else []⟩

/-- One pass over the sealed occupancies. -/
def collect (f : String → Report) : List String → Report
  | [] => ⟨valid, []⟩
  | k :: ks => combine meet (f k) (collect f ks)

/-- Omission, an unresolved reference and an undecided verifier differ. -/
def explain (s : Store α) : Rule α → Report
  | .atom v => ⟨v, []⟩
  | .verify .omitted _ => ⟨violation, []⟩
  | .verify (.inline proof) check => ⟨check proof, []⟩
  | .verify (.ref pin) check =>
    match s pin with
    | none => ⟨unknown, [pin]⟩
    | some proof => ⟨check proof, []⟩
  | .both a b => combine meet (explain s a) (explain s b)
  | .either a b => combine join (explain s a) (explain s b)
  | .every keys body => collect (fun k => explain s (body k)) keys

private theorem collect_verdict (f : String → Report) (keys : List String) :
    (collect f keys).verdict = universal (fun k => (f k).verdict) keys := by
  induction keys with
  | nil => rfl
  | cons _ _ ih => simp only [collect, combine, universal, ih]

/-- Erasing the explanation recovers ordinary witness evaluation for all
rules, including conflicting alternatives and repeated or empty domains. -/
theorem explain_agrees_with_verify (s : Store α) (r : Rule α) :
    (explain s r).verdict = eval s r := by
  induction r with
  | atom => rfl
  | verify src f =>
    cases src with
    | ref pin => cases h : s pin <;> simp [explain, eval, leaf, h]
    | _ => rfl
  | both _ _ il ir | either _ _ il ir => simp only [explain, eval, combine, il, ir]
  | every _ _ ih => simp only [explain, collect_verdict, eval, ih]

private theorem combine_mem {op : VerificationResult → VerificationResult → VerificationResult}
    {a b : Report} {p : String} (h : p ∈ (combine op a b).missing) :
    (combine op a b).verdict = unknown ∧ (p ∈ a.missing ∨ p ∈ b.missing) := by
  simp only [combine] at *
  split at h <;> simp_all

private theorem collect_mem {f : String → Report} {keys : List String} {p : String}
    (h : p ∈ (collect f keys).missing) :
    (collect f keys).verdict = unknown ∧ ∃ k ∈ keys, p ∈ (f k).missing := by
  induction keys with
  | nil => simp [collect] at h
  | cons k ks ih =>
    obtain ⟨v, h⟩ := combine_mem (by simpa only [collect] using h :
      p ∈ (combine meet (f k) (collect f ks)).missing)
    refine ⟨v, ?_⟩
    rcases h with here | rest
    · exact ⟨k, List.mem_cons_self, here⟩
    obtain ⟨x,hx,found⟩ := (ih rest).2
    exact ⟨x, List.mem_cons_of_mem _ hx, found⟩

/-- No fetch is requested for a terminal result, an already supplied object
or a reference outside the grounded rule. -/
theorem missing_sound (s : Store α) (r : Rule α) (p : String)
    (h : p ∈ (explain s r).missing) :
    (explain s r).verdict = unknown ∧ s p = none ∧ Mentions p r := by
  induction r with
  | atom => simp [explain] at h
  | verify src f =>
    cases src with
    | ref pin => cases e : s pin <;> simp_all [explain, Mentions]
    | _ => simp [explain] at h
  | both a b il ir | either a b il ir =>
    simp only [explain, Mentions] at *
    obtain ⟨v,hl | hr⟩ := combine_mem h
    · exact ⟨v,(il hl).2.1, .inl (il hl).2.2⟩
    · exact ⟨v,(ir hr).2.1, .inr (ir hr).2.2⟩
  | every keys body ih =>
    simp only [explain, Mentions] at *
    obtain ⟨v,k,hk,found⟩ := collect_mem h
    exact ⟨v,(ih k found).2.1,k,hk,(ih k found).2.2⟩

/-- Diagnostics see the final code only after the last charged instruction.
They cannot add steps or turn exhaustion into a completed execution. -/
def observed (step : Budget.Machine α) (label : α → Nat) :
    Nat → α → Option (VerificationResult × Nat)
  | 0, _ => none
  | n+1, s => match step s with
    | .inl v => some (v, label s)
    | .inr t => observed step label n t

/-- Erasure preserves exactly the same fuel boundary, even for divergent machines. -/
theorem observed_erases (step : Budget.Machine α) (label : α → Nat) (fuel : Nat) (s : α) :
    (observed step label fuel s).map Prod.fst = Budget.run step fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih => cases h : step s <;> simp [observed, Budget.run, h, ih]

end CBCL.Witness.Diagnostics
