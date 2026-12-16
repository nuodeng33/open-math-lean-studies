import MAISDecayAction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Length control directly from local square-root coercivity. Regularizing
the square root before integration avoids an implicit differentiability
claim at times when the energy reaches the minimum. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology MeasureTheory

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r : ℝ} {x v : ℝ → Weights ι G} {a b k L δ : ℝ}

open private MAIS.Decay.coordinate_sq_le_networkSqNorm from MAISDecayObjective

omit [Group G] in
theorem norm_le_radius (z : Weights ι G) : ‖z‖ ≤ Real.sqrt (sizeSq z) := by
  have H (u : ℝ) (hu : u^2 ≤ sizeSq z) : ‖u‖ ≤ Real.sqrt (sizeSq z) := by
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu
  have hh := MAIS.Decay.coordinate_sq_le_networkSqNorm z.1 z.2.1 z.2.2
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨fun i j => H _ (hh i j).1,fun i j => H _ (hh i j).2.1,fun i j => H _ (hh i j).2.2⟩

private theorem tilt_slope {w e d : ℝ} (hδ : 0 < δ) (he : 0 ≤ e)
    (hw : w^2 ≤ d) (hk : k^2 * e ≤ d) :
    -d / (2 * Real.sqrt (e+δ^2)) + (k/2 * w - k^2*δ/4) ≤ 0 := by
  let q := Real.sqrt (e+δ^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqδ : δ ≤ q := by
    calc
      _ = Real.sqrt (δ^2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left he)
  have hqq : q^2 = e+δ^2 := Real.sq_sqrt (by positivity)
  have he1 := sq_nonneg (w-k*q)
  rw [sub_sq,mul_pow,hqq] at he1
  change -d / (2*q) + _ ≤ 0
  rw [← le_neg_iff_add_nonpos_left,←neg_div,neg_neg,le_div_iff₀ (by positivity)]
  linarith only [hw,hk,he1,mul_le_mul_of_nonneg_left hqδ (show 0 ≤ k^2*δ by positivity)]

private theorem IsClarkeFlow.regularized_length (h : IsClarkeFlow r x v)
    (ha : 0 ≤ a) (hab : a ≤ b) (hk : 0 < k) (hδ : 0 < δ)
    (hE : L ≤ energy r (x b))
    (hg : ∀ᵐ t : ℝ, t ∈ Ioo a b → k^2 * (energy r (x t)-L) ≤ sizeSq (v t)) :
    k/2 * dist (x b) (x a) ≤ Real.sqrt (energy r (x a)-L+δ^2) + (b-a)*(k^2*δ/4) := by
  let f := fun z : Weights ι G => Real.sqrt (energy r z-L+δ^2)
  let d := fun t => k/2 * ‖v t‖ - k^2*δ/4
  have hb := ha.trans hab
  have hv := (h.velocity_integrable hb).norm
  have hi : IntegrableOn d (Icc 0 b) := (hv.const_mul (k/2)).sub
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hc : ContinuousOn (f ∘ x) (Icc 0 b) :=
    ((((energy_charts r).cont.comp_continuousOn
      (h.cont.mono Icc_subset_Ici_self)).sub continuousOn_const).add continuousOn_const).sqrt
  have hK (t) (ht : t ∈ Ico a b) : ∀ᶠ s in 𝓝[>] t, f (x s) - f (x t) ≤ (0 : ℝ) * ‖x s - x t‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : t ≤ s := le_of_lt hs
    have ht0 := ha.trans ht.1
    rw [zero_mul,sub_nonpos]
    apply Real.sqrt_le_sqrt
    have he : energy r (x s) ≤ energy r (x t) := h.energy_antitone ht0 (ht0.trans hts) hts
    linarith
  have H : f (x b) + (∫ t in a..b, d t) ≤ f (x a) := by
    apply h.action ha hab hi hc 0 hK
    filter_upwards [h.energy_ae hb,hg] with t ht hg' hu
    have ht0 := ha.trans_lt hu.1
    have he : 0 ≤ energy r (x t)-L := sub_nonneg.mpr
      (hE.trans (h.energy_antitone ht0.le hb hu.2.le))
    have hpos : 0 < energy r (x t)-L + δ^2 := by positivity
    have he' := (((ht ⟨ht0,hu.2⟩).sub_const L).add_const (δ^2)).sqrt hpos.ne'
    have hw := pow_le_pow_left₀ (norm_nonneg _) (norm_le_radius (v t)) 2
    rw [Real.sq_sqrt (sizeSq_nonneg _)] at hw
    exact ⟨_, he', tilt_slope hδ he hw (hg' hu)⟩
  have he : (∫ t in a..b, d t) =
      k/2 * (∫ t in a..b, ‖v t‖) - (b-a)*(k^2*δ/4) := by
    have ha' : IntervalIntegrable (fun t => k/2 * ‖v t‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (IntegrableOn.mono_set (hv.const_mul (k/2)) (Icc_subset_Icc_left ha))
    unfold d
    rw [intervalIntegral.integral_sub ha' intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  rw [he] at H
  have hh : dist (x b) (x a) ≤ ∫ t in a..b, ‖v t‖ := by
    rw [dist_eq_norm,h.delta ha hab,intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hnn : 0 ≤ f (x b) := Real.sqrt_nonneg _
  change _ ≤ f (x a) + _
  linarith only [hnn,H,mul_le_mul_of_nonneg_left hh (show 0 ≤ k/2 by positivity)]

theorem IsClarkeFlow.length_bound (h : IsClarkeFlow r x v)
    (ha : 0 ≤ a) (hab : a ≤ b) (hk : 0 < k) (hE : L ≤ energy r (x b))
    (hg : ∀ᵐ t : ℝ, t ∈ Ioo a b → k^2 * (energy r (x t)-L) ≤ sizeSq (v t)) :
    k/2 * dist (x b) (x a) ≤ Real.sqrt (energy r (x a)-L) := by
  let F := fun δ : ℝ => Real.sqrt (energy r (x a)-L+δ^2) + (b-a)*(k^2*δ/4)
  have hf : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (Real.sqrt (energy r (x a)-L))) := by
    have H : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hf.continuousWithinAt.tendsto
    simpa [F] using H
  exact ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact h.regularized_length ha hab hk hδ hE hg)

#print axioms norm_le_radius
#print axioms IsClarkeFlow.length_bound
end
end MAIS.Decay
