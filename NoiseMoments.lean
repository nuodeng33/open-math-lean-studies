module

public import PositiveNoise

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}

theorem gauss_marginal (i : Fin n) (v : ℝ≥0) :
    MeasurePreserving (fun z : RawNoise n => z i) (iid n v) (gaussianReal 0 v) :=
  measurePreserving_eval (fun _ => gaussianReal 0 v) i

theorem gauss_power (i : Fin n) (v : ℝ≥0) : Integrable (fun z => z i ^ 2) (iid n v) ∧
    (∫ z, z i ^ 2 ∂iid n v) = v := by
  have hp : MemLp (fun x => x) 2 (gaussianReal 0 v) := by
    exact memLp_id_gaussianReal (μ := 0) (v := v) 2
  have he := (gauss_marginal i v).map_eq
  refine ⟨((gauss_marginal i v).integrable_comp hp.integrable_sq.aestronglyMeasurable).mpr
    hp.integrable_sq,?_⟩
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  refine Eq.trans ?_ h
  rw [← he, integral_map (gauss_marginal i v).measurable.aemeasurable (by fun_prop)]

theorem gauss_mean (i : Fin n) (v : ℝ≥0) : Integrable (fun z => z i) (iid n v) ∧
    (∫ z, z i ∂iid n v) = 0 := by
  have hp : Integrable (fun x => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have he := (gauss_marginal i v).map_eq
  refine ⟨((gauss_marginal i v).integrable_comp hp.aestronglyMeasurable).mpr hp,?_⟩
  refine Eq.trans ?_ (integral_id_gaussianReal (μ := 0) (v := v))
  rw [← he, integral_map (gauss_marginal i v).measurable.aemeasurable (by fun_prop)]

theorem gaussian_moment (n : ℕ) (v : ℝ≥0) :
    Integrable (fun z => ‖WithLp.toLp 2 z‖ ^ 2) (iid n v) ∧
    (∫ z, ‖WithLp.toLp 2 z‖ ^ 2 ∂iid n v) = (n : ℝ) * v := by
  have he (z : RawNoise n) : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i, z i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [he]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (gauss_power i v).1
  refine ⟨integrable_finsetSum Finset.univ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp [(gauss_power _ v).2]

theorem gaussian_linear (w : Ambient n) (v : ℝ≥0) :
    Integrable (fun z => ⟪w, WithLp.toLp 2 z⟫) (iid n v) ∧
    (∫ z, ⟪w, WithLp.toLp 2 z⟫ ∂iid n v) = 0 := by
  have he (z : RawNoise n) : ⟪w, WithLp.toLp 2 z⟫ = ∑ i, z i * w i := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  simp only [he]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (gauss_mean i v).1.mul_const (w i)
  refine ⟨integrable_finsetSum Finset.univ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp [integral_mul_const, (gauss_mean _ v).2]

def combine (p : Ambient n × RawNoise n) : Ambient n := p.1 + WithLp.toLp 2 p.2

theorem combine_continuous (n : ℕ) : Continuous (combine (n := n)) :=
  continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd)

theorem noisy_moment [IsProbabilityMeasure μ] (hm : Moment μ) (v : ℝ≥0) :
    Moment (noisy μ v) := by
  have hcont : Continuous fun y : Ambient n => ‖y‖ ^ 2 := by fun_prop
  apply (integrable_map_measure hcont.aestronglyMeasurable (combine_continuous n).measurable.aemeasurable).mpr
  refine (((Integrable.comp_fst hm (iid n v)).add ((gaussian_moment n v).1.comp_snd μ)).const_mul
    (2:ℝ)).mono' (hcont.comp (combine_continuous n)).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖‖p.1 + WithLp.toLp 2 p.2‖ ^ 2‖ ≤ 2 * (‖p.1‖ ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖p.1‖ - ‖WithLp.toLp 2 p.2‖)])

theorem gaussian_corollary [IsProbabilityMeasure μ] (hm : Moment μ)
    (hn : 2 ≤ n) (hl : 0 < lam) (hv : v ≠ 0) {U : Dict (Ambient n) m}
    (hu : Optimal lam (noisy μ v) U) :
    Function.Injective U ∧ ∀ j, Required lam (noisy μ v) U j :=
  gaussian_activity hn hl hv (noisy_moment hm v) hu
end Dictionary
