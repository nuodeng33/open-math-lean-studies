module
public import OracleMass
@[expose] public section

/-! Effective arbitrary-tolerance selection probability, for positive
initial scale supplied by rational enclosures. The known zero-scale
point mass is handled separately: no decision about equality of reals
is smuggled into the search. -/
open Filter MeasureTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed

/-- Rational enclosure names. In addition to the numerical functions,
only erased proof terms are needed. A modulus is not required. -/
structure Names (a : ℕ → Box) (x : ℝ) : Prop where
  valid : ∀ n, (a n).Holds x
  shrinks : Narrows a x

variable {m L : ℕ} {v : ℝ≥0} {η : ℝ} {H U : ℕ → Box} {δ : ℚ}

def bracket (m L : ℕ) (H U : ℕ → Box) (n : ℕ) : Box :=
  let V := (U n).times (U n)
  ⟨reported m L true n (H n) V, 1 - reported m L false n (H n) V⟩

noncomputable def target (m L : ℕ) (η : ℝ) (v : ℝ≥0) : ℝ :=
  (initial m v).real (outcome m L η true)

theorem target_limit (m L : ℕ) (hη : 0 < η) (v : ℝ≥0) :
    Tendsto (fun n => ((initial m v)
      {S : Net m | 0 < f (run L η S n) (probe L)}).toReal) atTop (𝓝 (target m L η v)) :=
  selection_limit (initial m v) L hη

theorem target_compl (m L : ℕ) (η : ℝ) (v : ℝ≥0) :
    (initial m v).real (outcome m L η false) = 1 - target m L η v := by
  have h := measureReal_compl (μ := initial m v) (outcome_measurable m L η true)
  rw [probReal_univ] at h
  exact h

theorem target_zero (m L : ℕ) (η : ℝ) : target m L η 0 = 0 := by
  have hz : ∀ᵐ S ∂initial m 0, S ∉ outcome m L η true := by
    filter_upwards [initial_zero m] with S hs
    subst S
    have hd : dead L (run L η (0 : Net m) 0) := by
      intro j i
      change z (0 : Hidden) i ≤ 0
      simp [z,gate]
    change (0 : Net m) ∉ ⋃ n, success m L η n
    rw [Set.mem_iUnion]
    rintro ⟨n,hn⟩
    change 0 < f (run L η (0 : Net m) n) (probe L) at hn
    have ht := (run_traj L η (0 : Net m)).dead_freezes hd n
    rw [zero_add] at ht
    rw [ht] at hn
    change 0 < f (0 : Net m) (probe L) at hn
    simp [f,term] at hn
  have hh : initial m 0 (outcome m L η true) = 0 := by
    simpa using (ae_iff.mp hz)
  rw [target,measureReal_def,hh,ENNReal.toReal_zero]

theorem variance_names (hu : Names U (Real.sqrt v)) :
    Names (fun n => (U n).times (U n)) (v:ℝ) := by
  constructor
  · intro n
    simpa only [Real.mul_self_sqrt (by positivity : 0 ≤ (v:ℝ))] using
      (hu.valid n).times (hu.valid n)
  · simpa only [Real.mul_self_sqrt (by positivity : 0 ≤ (v:ℝ))] using
      hu.shrinks.times hu.shrinks

theorem bracket_names (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) :
    Names (bracket m L H U) (target m L η v) := by
  have hV := variance_names hu
  constructor
  · intro n
    refine ⟨reported_le hv (hV.valid n) hη (hh.valid n) m L true n,?_⟩
    have hi := reported_le hv (hV.valid n) hη (hh.valid n) m L false n
    rw [target_compl] at hi
    simp only [bracket,Rat.cast_sub,Rat.cast_one]
    exact le_sub_comm.mp hi
  · have ht := reported_limit hv hV.valid hV.shrinks hη hh.valid hh.shrinks m L true
    have hf := reported_limit hv hV.valid hV.shrinks hη hh.valid hh.shrinks m L false
    rw [target_compl] at hf
    refine ⟨ht,?_⟩
    simpa [bracket] using hf.const_sub 1

def narrow (δ : ℚ) (a : Box) : Bool := decide (a.r - a.l < δ)

theorem found (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) (hδ : 0 < δ) :
    ∃ n, narrow δ (bracket m L H U n) = true := by
  have ht := (bracket_names hη hv hh hu m L).shrinks
  have hr := ht.2.sub ht.1
  rw [sub_self] at hr
  obtain ⟨n,hn⟩ := (hr.eventually_lt_const (by exact_mod_cast hδ : (0:ℝ) < δ)).exists
  refine ⟨n,decide_eq_true ?_⟩
  exact_mod_cast hn

/-- Executable least-stage search. Nat.find uses a decidable predicate,
testing the rational width; neither v nor η nor the target is an input. -/
def compute (m L : ℕ) (H U : ℕ → Box) (δ : ℚ)
    (h : ∃ n, narrow δ (bracket m L H U n) = true) : Box :=
  bracket m L H U (Nat.find h)

/-- Direct statement in terms of the original trained strict probe probabilities. -/
theorem compute_spec (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) (hδ : 0 < δ) :
    let a := compute m L H U δ (found hη hv hh hu m L hδ)
    a.r - a.l < δ ∧ ∃ q : ℝ, a.Holds q ∧
      Tendsto (fun n => ((initial m v)
        {S : Net m | 0 < f (run L η S n) (probe L)}).toReal) atTop (𝓝 q) := by
  let h := found hη hv hh hu m L hδ
  exact ⟨of_decide_eq_true (Nat.find_spec h),target m L η v,
    (bracket_names hη hv hh hu m L).valid (Nat.find h),target_limit m L hη v⟩

#print axioms target_zero
#print axioms bracket_names
#print axioms compute_spec
end MAIS.CoinLine.Cert
