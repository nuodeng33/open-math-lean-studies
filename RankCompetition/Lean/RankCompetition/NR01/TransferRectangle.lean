module

public import RankCompetition.NR01.TransferDecay
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration on rectangles strictly inside the upper half-plane.
The only boundary hypothesis is an almost-everywhere pointwise limit
bounded below by a given integrable function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval

namespace RankCompetition.NR01.Transfer

structure PositiveDiv (f g : Field) : Prop where
  reg : ∀ z : Pt, 0 < z.2 → Once f z ∧ Once g z
  sign : ∀ z : Pt, 0 < z.2 → 0 ≤ Dx f z + Dt g z

variable {f g : Field} {R ε M K : ℝ}

lemma PositiveDiv.rectangle (h : PositiveDiv f g)
    (he : 0 < ε) (hr : ε ≤ R) :
    0 ≤ (((∫ x in -R..R, g (x,R)) - ∫ x in -R..R, g (x,ε)) +
      ∫ t in ε..R, f (R,t)) - ∫ t in ε..R, f (-R,t) := by
  let a : Pt := (-R,ε)
  let b : Pt := (R,R)
  let D := fun z => fderiv ℝ f z (1,0) + fderiv ℝ g z (0,1)
  have hl : a ≤ b := ⟨by dsimp [a,b]; linarith, hr⟩
  have ht (z : Pt) (hz : z ∈ Icc a b) : 0 < z.2 := he.trans_le hz.1.2
  have hu (z : Pt) (hz : z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : 0 < z.2 := he.trans hz.2.1
  have hc : ContinuousOn D (Icc a b) := by
    intro z hz
    obtain ⟨u,v⟩ := h.reg z (ht z hz)
    exact (((ContDiffAt.continuousAt_fderiv u one_ne_zero).clm_apply continuousAt_const).add
      ((ContDiffAt.continuousAt_fderiv v one_ne_zero).clm_apply continuousAt_const)).continuousWithinAt
  have ei := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) a b hl
    (fun z hz => (h.reg z (ht z hz)).1.diff.continuousAt.continuousWithinAt)
    (fun z hz => (h.reg z (ht z hz)).2.diff.continuousAt.continuousWithinAt)
    (fun z hz => (h.reg z (hu z hz)).1.diff.hasFDerivAt)
    (fun z hz => (h.reg z (hu z hz)).2.diff.hasFDerivAt)
    (hc.integrableOn_compact isCompact_Icc)
  refine le_trans ?_ ei.le
  apply setIntegral_nonneg measurableSet_Icc
  intro z hz
  apply nonneg_of_mul_nonneg_right _ (ht z hz)
  rw [mul_add]
  exact h.sign z (ht z hz)

lemma bottom_bound (h : PositiveDiv f g) (hK : 0 ≤ K) (hd : Decay f g M K)
    (he : 0 < ε) (hr : ε ≤ R) (hm : M ≤ R) :
    (∫ x in -R..R, g (x,ε)) ≤ (4*K) / R := by
  have hp := he.trans_le hr
  have hl : -R ≤ R := by linarith
  have hu : |∫ x in -R..R, g (x,R)| ≤ (K/R^2)*|R - -R| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity : 0 < R^2)]
    exact (hd (x,R) hp R hp (.inr ⟨hm,.inr le_rfl⟩)).2
  have hv (x : ℝ) (hx : R ≤ |x|) :
      |∫ t in ε..R, f (x,t)| ≤ (K/R^2)*|R - ε| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hr] at ht
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity : 0 < R^2)]
    exact (hd (x,t) (he.trans ht.1) R hp (.inr ⟨hm,.inl hx⟩)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hu
  have hv₁ := hv R (le_abs_self _)
  have hv₂ := hv (-R) (by rw [abs_neg]; exact le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hv₁ hv₂
  have hb : K/R^2 * R = K/R := by field_simp
  have hg : 0 ≤ K/R^2 * ε := by positivity
  have hq : (4*K)/R = 4*(K/R) := by ring
  linarith only [h.rectangle he hr, (abs_le.mp hu).2, (abs_le.mp hv₁).2,
    (abs_le.mp hv₂).1, hb,hg,hq]

def LowerTrace (g : Field) (ρ : ℝ → ℝ) :=
  ∀ᵐ x ∂(volume : Measure ℝ), ∃ y, ρ x ≤ y ∧ Tendsto (fun t => g (x,t)) (𝓝[>] 0) (𝓝 y)

lemma PositiveDiv.bottom_integrable (h : PositiveDiv f g) (R : ℝ) (he : 0 < ε) :
    IntegrableOn (fun x => g (x,ε)) (Ioc (-R) R) := by
  have hc : Continuous (fun x => g (x,ε)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h.reg (x,ε) he).2.diff.continuousAt.comp
      (f := fun y : ℝ => (y,ε)) (continuousAt_id.prodMk_nhds continuousAt_const)
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma finite_trace_bound (h : PositiveDiv f g) (hK : 0 ≤ K) (hd : Decay f g M K)
    (hr : 0 < R) (hm : M ≤ R) {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Ioc (-R) R))
    (ht : LowerTrace g ρ) :
    (∫ x in Ioc (-R) R, ρ x) ≤ (4*K)/R := by
  let μ : Measure ℝ := volume.restrict (Ioc (-R) R)
  let F := fun t x => min (g (x,t)) (ρ x)
  have hi (t : ℝ) (ht' : 0 < t) : Integrable (F t) μ :=
    Integrable.inf (h.bottom_integrable R ht') hρ
  have hb : Integrable (fun x => K + |ρ x|) μ := (integrable_const K).add (Integrable.abs hρ)
  have hlim : Tendsto (fun t => ∫ x, F t x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, ρ x ∂μ)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ hb
    · filter_upwards [ae_restrict_of_ae ht] with x hx
      obtain ⟨y,hy,he⟩ := hx
      have hz := he.min (tendsto_const_nhds (x := ρ x))
      rw [min_eq_right hy] at hz
      exact hz
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (hi t ht').aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      filter_upwards with x
      have he := (hd (x,t) ht' 1 zero_lt_one (.inl rfl)).2
      rw [one_pow,mul_one] at he
      rw [Real.norm_eq_abs]
      unfold F
      rcases le_total (g (x,t)) (ρ x) with hl | hl
      · rw [min_eq_left hl]
        exact he.trans (le_add_of_nonneg_right (abs_nonneg _))
      rw [min_eq_right hl]
      exact le_add_of_nonneg_left hK
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with t hpos hlt
  have hu := bottom_bound h hK hd hpos hlt.2.le hm
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)] at hu
  exact le_trans (integral_mono (hi t hpos) (h.bottom_integrable R hpos)
    (fun x => min_le_left _ _)) hu

theorem half_plane (h : PositiveDiv f g) (hK : 0 ≤ K) (hd : Decay f g M K)
    {ρ : ℝ → ℝ} (ht : LowerTrace g ρ) {I : ℝ}
    (hi : ∀ R : ℝ, M ≤ R → IntegrableOn ρ (Ioc (-R) R) ∧
      (∫ x in Ioc (-R) R, ρ x) = I) : I ≤ 0 := by
  by_contra! hI
  let R := max M (4*K/I+1)
  have hp : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hm : M ≤ R := le_max_left _ _
  have he := finite_trace_bound h hK hd hp hm (hi R hm).1 ht
  rw [(hi R hm).2, le_div_iff₀ hp] at he
  have hq : 4*K/I < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  rw [div_lt_iff₀ hI] at hq
  linarith

end RankCompetition.NR01.Transfer
