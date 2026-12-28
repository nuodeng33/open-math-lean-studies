module
public import RollingFourier.ComplexTail
public import RollingFourier.FrequencyMarkov

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset WeightedSinc DiscreteFourier
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The actual empirical Fourier law on T iid proposal values is uniform
on positions, retaining repeated values. This identifies its deviation
with the normalized centered complex sum. -/
lemma empirical_fourier_centered (w : A → ℝ) (x : A → ℤ) (T : ℕ) (hT : 0 < T)
    (ω : Fin T → A) (t : ℝ) :
    (∑ i, (tone (x (ω i)) t - WeightedSinc.fourier w x t)) =
      (T:ℂ) * (WeightedSinc.fourier (prefixWeight : Fin T → ℝ) (x ∘ ω) t -
      WeightedSinc.fourier w x t) := by
  rw [sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold WeightedSinc.fourier prefixWeight
  simp only [Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,Function.comp_apply,
    ← Finset.mul_sum]
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- For each fixed frequency, a genuine iid sample of T proposals drawn
from the real weighted source law obeys the exponential complex Fourier
deviation bound. The denominator is 8 and the exponent is T δ². -/
theorem empirical_fourier_tail (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (T : ℕ) (hT : 0 < T) (t δ : ℝ) (hδ : 0 ≤ δ) :
    (Measure.pi (fun _ : Fin T => (lawPMF w hw hm).toMeasure)).real
      {ω | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ) (x ∘ ω) t -
        WeightedSinc.fourier w x t‖} ≤
      4*Real.exp (-(T:ℝ)*δ^2/8) := by
  have hre : (WeightedSinc.fourier w x t).re =
      ∫ a, (tone (x a) t).re ∂(lawPMF w hw hm).toMeasure := by
    rw [law_integral]
    simp [WeightedSinc.fourier,Complex.re_sum,Complex.mul_re]
  have him : (WeightedSinc.fourier w x t).im =
      ∫ a, (tone (x a) t).im ∂(lawPMF w hw hm).toMeasure := by
    rw [law_integral]
    simp [WeightedSinc.fourier,Complex.im_sum,Complex.mul_im]
  have H := iid_complex_tail (lawPMF w hw hm) (fun a => tone (x a) t) T
    (fun a => (tone_unit (x a) t).le) (WeightedSinc.fourier w x t) hre him
      ((T:ℝ)*δ) (by positivity)
  have hR : 0 < (T:ℝ) := by exact_mod_cast hT
  have heq : {ω : Fin T → A | (T:ℝ)*δ ≤ ‖∑ i, (tone (x (ω i)) t - WeightedSinc.fourier w x t)‖} =
      {ω | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ) (x ∘ ω) t - WeightedSinc.fourier w x t‖} := by
    ext ω
    change ((T:ℝ)*δ ≤ _) ↔ δ ≤ _
    rw [empirical_fourier_centered w x T hT ω t,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_iff_right₀ hR
  rw [heq] at H
  have hrate : -((T:ℝ)*δ/2)^2/(2*(T:ℝ)) = -(T:ℝ)*δ^2/8 := by
    field_simp
    ring
  rwa [hrate] at H

/-- The original §4 frequency exception check is now a consequence of
the iid model, not a new assumption of a deterministic transfer theorem.
For δ=n^(-9/20), η=n^(-12), plug into the explicit probability bound. -/
theorem empirical_frequency_check (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (T : ℕ) (hT : 0 < T) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 < η) :
    (Measure.pi (fun _ : Fin T => (lawPMF w hw hm).toMeasure)).real
      {ω | η ≤ (volume.restrict (Set.Icc (0:ℝ) 1)).real
        {t | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ) (x ∘ ω) t -
          WeightedSinc.fourier w x t‖}} ≤
      (4*Real.exp (-(T:ℝ)*δ^2/8))/η := by
  apply frequency_markov
  · intro ω
    exact measurableSet_le measurable_const
      (((WeightedSinc.fourier_continuous _ _).sub (WeightedSinc.fourier_continuous _ _)).norm.measurable)
  · exact hη
  · intro t _
    exact empirical_fourier_tail w x hw hm T hT t δ hδ

end
end MultiplicationBudget.RollingFourier
