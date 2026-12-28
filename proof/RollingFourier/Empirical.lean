module
public import RollingFourier.OneStep
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Actual finite weighted law as a probability measure; real weights
are not rounded or replaced by rational or uniform weights. -/
def lawPMF (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw a),hm,ENNReal.ofReal_one])

lemma law_integral (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (f : A → ℝ) :
    (∫ a, f a ∂(lawPMF w hw hm).toMeasure) = ∑ a, w a * f a := by
  rw [PMF.integral_eq_sum]
  simp [lawPMF,ENNReal.toReal_ofReal,hw,smul_eq_mul]

/-- Exact independent proposals at a fixed window prefix. Each coordinate
has the same source law; the product measure gives independence. The
bound is one-sided, for an observable in [-1,1], and has the original
exponential order in sample count and squared error. -/
theorem iid_centered_tail (p : PMF A) (f : A → ℝ) (T : ℕ)
    (hf : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin T => p.toMeasure)).real
      {ω | ε ≤ ∑ i, (f (ω i) - ∫ a, f a ∂p.toMeasure)} ≤
      Real.exp (-ε^2/(2*(T:ℝ))) := by
  let μ := Measure.pi (fun _ : Fin T => p.toMeasure)
  let g := fun a => f a - ∫ a, f a ∂p.toMeasure
  have hg : Measurable g := measurable_of_finite _
  have h_indep : iIndepFun (fun (i : Fin T) (ω : Fin T → A) => g (ω i)) μ :=
    iIndepFun_pi (fun _ => hg.aemeasurable)
  have h_sub : HasSubgaussianMGF g 1 p.toMeasure := by
    have h := hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable
      (ae_of_all p.toMeasure hf)
    have hparam : ((‖(1:ℝ)-(-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      apply NNReal.eq
      norm_num
    rw [hparam] at h
    exact h
  have h_subG (i : Fin T) :
      HasSubgaussianMGF (fun ω : Fin T → A => g (ω i)) 1 μ := by
    change HasSubgaussianMGF (g ∘ (fun ω : Fin T → A => ω i)) 1 μ
    apply HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
    rw [(measurePreserving_eval (fun _ : Fin T => p.toMeasure) i).map_eq]
    exact h_sub
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep
    (s := univ) (c := fun _ => (1:ℝ≥0)) (fun i _ => h_subG i) hε
  simpa [μ,g] using h

end
end MultiplicationBudget.RollingFourier
