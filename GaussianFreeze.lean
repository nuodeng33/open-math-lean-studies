module

public import GaussianRow
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Xu §4, the unconditioned late-freezing mass on F and the corresponding
strict probe-selection probability error. No independence is asserted after
time zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal symmDiff
namespace MAIS.CoinLine.Mixed

abbrev initial (m : ℕ) (v : ℝ≥0) : Measure (Net m) :=
  Measure.pi fun _ : Fin m => rowLaw v

variable {m L K : ℕ} {ε η : ℝ} {S : Net m}

theorem small_band (L : ℕ) (v : ℝ≥0) {D : ℝ} (hD : 0 < D) :
    (rowLaw v).real (band L D) ≤ 3 / (√(2 * π) * D) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ v) with h | h
  · subst v
    have hn : (0, (0,0,0)) ∉ band L D := by
      rintro ⟨s,d,hp,_⟩
      obtain ⟨i,hi,_⟩ := hp.crit.hit
      have h := mem_live.mp hi
      simp [g,gate] at h
    simp only [Measure.real,rowLaw,hiddenLaw,γ,gaussianReal_zero_var,
      Measure.dirac_prod_dirac, Measure.dirac_apply' _ (band_m _ _),
      Set.indicator_of_notMem hn, ENNReal.toReal_zero]
    positivity
  · exact row_bound L h hD

theorem gaussian_sharp (m : ℕ) (v : ℝ≥0) (hv : Valid L ε η) (hK : 0 < K) :
    (initial m v).real (late m L ε η K) ≤
      (m : ℝ) * (3 / (√(2 * π) * (η * minWeight L ε * K))) := by
  let D := η * minWeight L ε * K
  have hD : 0 < D := mul_pos (mul_pos hv.pos hv.min_pos) (by exact_mod_cast hK)
  let E (j : Fin m) := (fun S : Net m => S j) ⁻¹' band L D
  have row (j : Fin m) : (initial m v).real (E j) ≤ 3 / (√(2 * π) * D) := by
    have he := (measurePreserving_eval (fun _ : Fin m => rowLaw v) j).map_eq
    change (initial m v).map (fun S => S j) = rowLaw v at he
    have hE : initial m v (E j) = rowLaw v (band L D) := by
      rw [← he, Measure.map_apply (measurable_pi_apply j) (band_m L D)]
    unfold Measure.real
    rw [hE]
    exact small_band L v hD
  calc
    _ ≤ (initial m v).real (⋃ j, E j) := measureReal_mono (late_subset m hv hK)
    _ ≤ ∑ j, (initial m v).real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin m, 3 / (√(2 * π) * D) := Finset.sum_le_sum fun j _ => row j
    _ = _ := by simp [D]

theorem sharp_le_paper : 3 / √(2 * π) ≤ 4 / π := by
  have hπ := Real.pi_pos
  have hs : 0 < √(2 * π) := by positivity
  apply (div_le_div_iff₀ hs hπ).mpr
  apply le_of_sq_le_sq _ (by positivity)
  have hq : 9 * π ≤ 32 := by linarith only [Real.pi_lt_d2]
  nlinarith only [mul_le_mul_of_nonneg_right hq hπ.le,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * π)]

/-- The stated bound for all independent N(0,v) coordinate laws, v = σ². -/
theorem gaussian_freezing (m : ℕ) (v : ℝ≥0) (hv : Valid L ε η) (hK : 0 < K) :
    (initial m v).real (late m L ε η K) ≤
      min 1 (4 * (m : ℝ) / (π * η * minWeight L ε * K)) := by
  refine le_min ((measureReal_mono (Set.subset_univ _) (μ := initial m v)).trans_eq
    probReal_univ) ((gaussian_sharp m v hv hK).trans ?_)
  have hp : 0 < η * minWeight L ε * K :=
    mul_pos (mul_pos hv.pos hv.min_pos) (by exact_mod_cast hK)
  calc
    _ = (m : ℝ) * (3 / √(2 * π) / (η * minWeight L ε * K)) := by rw [div_div]
    _ ≤ (m : ℝ) * (4 / π / (η * minWeight L ε * K)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sharp_le_paper hp.le)
        (Nat.cast_nonneg _)
    _ = _ := by rw [div_div, ← mul_div_assoc, mul_comm (m : ℝ), ← mul_assoc, ← mul_assoc]

theorem dead_stable (h : ∀ j, off L (evolve L ε η S K j).2) (n : ℕ) (hn : K ≤ n) :
    evolve L ε η S n = evolve L ε η S K := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    change update L ε η (evolve L ε η S n) = _
    rw [ih]
    exact funext fun j => off_fixed (h j)

/-- Kfreeze > K means no time at or before K has all training gates off. -/
theorem late_iff :
    S ∈ late m L ε η K ↔
      Basin L S ∧ ¬∃ n ≤ K, ∀ j, off L (evolve L ε η S n j).2 := by
  constructor
  · rintro ⟨hb,j,hj⟩
    refine ⟨hb, ?_⟩
    rintro ⟨n,hn,h⟩
    rw [dead_stable h K hn] at hj
    exact hj (h j)
  · rintro ⟨hb,hn⟩
    refine ⟨hb, ?_⟩
    by_contra! h
    exact hn ⟨K, le_rfl, h⟩

def selected (m L : ℕ) (ε η : ℝ) (n : ℕ) : Set (Net m) :=
  {S | Basin L S ∧ 0 < f (evolve L ε η S n) (probe L)}
def finalSelection (m L : ℕ) (ε η : ℝ) : Set (Net m) :=
  {S | Basin L S ∧ ∃ k, ∀ n ≥ k, 0 < f (evolve L ε η S n) (probe L)}

theorem err_subset (m L : ℕ) (ε η : ℝ) (K : ℕ) :
    selected m L ε η K ∆ finalSelection m L ε η ⊆ late m L ε η K := by
  intro S hs
  apply Set.mem_symmDiff.mp at hs
  have hb : Basin L S := hs.elim (fun h => h.1.1) (fun h => h.1.1)
  refine ⟨hb,?_⟩
  by_contra! h
  rcases hs with ⟨⟨_,hp⟩,hf⟩ | ⟨⟨_,k,hk⟩,hf⟩
  · apply hf
    exact ⟨hb,K,fun n hn => by rw [dead_stable h n hn]; exact hp⟩
  · apply hf
    have hp := hk (max k K) (le_max_left _ _)
    rw [dead_stable h _ (le_max_right _ _)] at hp
    exact ⟨hb,hp⟩

theorem probe_error (m : ℕ) (v : ℝ≥0) (hv : Valid L ε η) (hK : 0 < K) :
    |(initial m v).real (selected m L ε η K) - (initial m v).real (finalSelection m L ε η)| ≤
      min 1 (4 * (m : ℝ) / (π * η * minWeight L ε * K)) := by
  have hpos (n : ℕ) : Measurable fun S : Net m => 0 < f (evolve L ε η S n) (probe L) :=
    measurableSet_setOf.mp (measurableSet_lt measurable_const
      ((measurable_f m _).comp (evolve_m m L ε η n)))
  have hA : MeasurableSet (selected m L ε η K) := ((basin_m m L).and (hpos K)).setOf
  have hB : MeasurableSet (finalSelection m L ε η) :=
    ((basin_m m L).and (Measurable.exists fun k => Measurable.forall fun n =>
      (measurable_const (a := k ≤ n)).imp (hpos n))).setOf
  exact (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
    hB.nullMeasurableSet).trans ((measureReal_mono (err_subset m L ε η K)).trans
      (gaussian_freezing m v hv hK))

#print axioms late_iff
#print axioms gaussian_sharp
#print axioms gaussian_freezing
#print axioms probe_error
end MAIS.CoinLine.Mixed
