module
public import RollingFourier.Domination

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Set MeasureTheory Finset OriginalOuter WeightedSinc DiscreteFourier
noncomputable section

/-- Exact deterministic comparison underlying ROLLING-POOLS §5 (5).
The exceptional frequency term is charged only once per replaced factor.
Applications take a,b to be absolute characteristic functions, v the other
even-power factors, δ=n^(-9/20), s=n^(-1/4), η=n^(-12). -/
theorem good_frequency_compare (a b v : ℝ → ℝ) (h : ℕ)
    (E : Set ℝ) (δ s η : ℝ)
    (ha : Continuous a) (hb : Continuous b) (hv : Continuous v)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hb0 : ∀ t, 0 ≤ b t)
    (hv0 : ∀ t, 0 ≤ v t) (hv1 : ∀ t, v t ≤ 1)
    (hE : MeasurableSet E) (hη : (volume.restrict (Icc (0:ℝ) 1)).real E ≤ η)
    (hδ : 0 ≤ δ) (hs : 0 < s)
    (happrox : ∀ t ∈ Icc (0:ℝ) 1, t ∉ E → a t ≤ b t + δ) :
    (∫ t in Icc (0:ℝ) 1, a t ^ h * v t) ≤
      (1+δ/s)^h * (∫ t in Icc (0:ℝ) 1, b t ^ h * v t) + (s+δ)^h + η := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let c := (1+δ/s)^h
  let d := (s+δ)^h
  have hc : 0 ≤ c := pow_nonneg (by positivity) _
  have hd : 0 ≤ d := pow_nonneg (by positivity) _
  let g := fun t : ℝ => c *(b t ^ h * v t)
  have hi : Integrable (fun t => a t^h*v t) μ :=
    ((ha.pow h).mul hv).integrableOn_Icc
  have hg : Integrable g μ :=
    (continuous_const.mul ((hb.pow h).mul hv)).integrableOn_Icc
  have hj : Integrable (fun _ : ℝ => d) μ := continuous_const.integrableOn_Icc
  have hk : Integrable (E.indicator (fun _ : ℝ => (1:ℝ))) μ :=
    (integrable_indicator_iff hE).2 ((show Integrable (fun _ : ℝ => (1:ℝ)) μ from continuous_const.integrableOn_Icc).integrableOn)
  have hm : ∀ t ∈ Icc (0:ℝ) 1, a t^h*v t ≤
      (g t+d) + E.indicator (fun _ : ℝ => (1:ℝ)) t := by
    intro t ht
    have hgt : 0 ≤ g t := mul_nonneg hc (mul_nonneg (pow_nonneg (hb0 _) _) (hv0 _))
    by_cases he : t ∈ E
    · rw [Set.indicator_of_mem he]
      have hp : a t ^ h ≤ 1 := by
        simpa using pow_le_pow_left₀ (ha0 t) (ha1 t) h
      have hpv := mul_le_mul hp (hv1 t) (hv0 _) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    rw [Set.indicator_of_notMem he,add_zero]
    by_cases hlarge : s ≤ b t
    · have hr : δ ≤ (δ/s)*b t := by
        calc
          δ = (δ/s)*s := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (div_nonneg hδ hs.le)
      have hrel : a t ≤ (1+δ/s)*b t := by linarith [happrox t ht he]
      have hp := pow_le_pow_left₀ (ha0 t) hrel h
      rw [mul_pow] at hp
      have hvp := mul_le_mul_of_nonneg_right hp (hv0 t)
      change a t^h*v t ≤ c*(b t^h*v t) + d
      calc
        _ ≤ ((1+δ/s)^h * b t^h) * v t := hvp
        _ = c * (b t^h * v t) := by simp [c,mul_assoc]
        _ ≤ _ := le_add_of_nonneg_right hd
    · have hsmall : a t ≤ s+δ := (happrox t ht he).trans (add_le_add_left (le_of_not_ge hlarge) _)
      have hp := pow_le_pow_left₀ (ha0 t) hsmall h
      have hpv := mul_le_mul hp (hv1 t) (hv0 _) hd
      change _ ≤ g t+d
      linarith
  have H : (∫ t, a t ^ h * v t ∂μ) ≤
      ∫ t, (g t + d) + E.indicator (fun _ : ℝ => (1:ℝ)) t ∂μ :=
    integral_mono_ae hi ((hg.add hj).add hk)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hm))
  have heq : (∫ t, (g t + d) + E.indicator (fun _ : ℝ => (1:ℝ)) t ∂μ) =
      (∫ t, g t ∂μ) + (∫ _ : ℝ, d ∂μ) + μ.real E := by
    calc
      _ = (∫ t, g t+d ∂μ) + (∫ t, E.indicator (fun _ : ℝ => (1:ℝ)) t ∂μ) :=
        integral_add (hg.add hj) hk
      _ = _ := by
        have hadd : (∫ t, g t+d ∂μ) = (∫ t, g t ∂μ)+(∫ _ : ℝ, d ∂μ) := integral_add hg hj
        rw [hadd, integral_indicator_const _ hE,smul_eq_mul,mul_one]
  rw [heq] at H
  have hconst : (∫ _ : ℝ, d ∂μ) = d := by
    simp [μ,MeasureTheory.integral_const]
  have hgint : (∫ t, g t ∂μ) = c * (∫ t, b t ^ h * v t ∂μ) := integral_const_mul _ _
  rw [hgint,hconst] at H
  exact H.trans (add_le_add_right hη _)

end
end MultiplicationBudget.RollingFourier
