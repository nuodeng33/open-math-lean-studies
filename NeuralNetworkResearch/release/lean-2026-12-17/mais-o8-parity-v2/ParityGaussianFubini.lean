import ParityGaussianDensity
/-! # Both integration orders are valid for the actual absolutely integrable band -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


variable {μ : Measure ℝ} [IsFiniteMeasure μ] {t A q : ℝ → ℝ} {K : ℝ→ℝ→ℝ}

theorem section_swap {β R C H Cstar m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hR : 0 < R) (hC : 0 ≤ C)
    (ht : Measurable t) (hA : Measurable A) (hq : Measurable q)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2))
    (ht' : ∀ᵐ s ∂μ, 0 ≤ t s) (hA' : ∀ᵐ s ∂μ, m ≤ A s)
    (hq' : ∀ᵐ s ∂μ, |q s| ≤ H) (ha : AreaBound μ R C K) :
    sectionIntegral μ t A q K β R Cstar =
      Cstar*∫ r in Ioo (0:ℝ) R, ∫ s,
        exp (-β*t s)*q s*K s r*kernel 2 (β*A s) r ∂μ := by
  let N := volume.restrict (Ioo (0:ℝ) R)
  let f (s r : ℝ) := exp (-β*t s)*q s*K s r*kernel 2 (β*A s) r
  let M := H*(1+C*R)
  have hfme : Measurable (Function.uncurry f) := by unfold f Function.uncurry kernel;fun_prop
  have hh : Integrable (Function.uncurry f) (μ.prod N) := by
    have hbnd : Integrable (fun z : ℝ × ℝ => M*kernel 2 (β*m) z.2) (μ.prod N) :=
      (integrable_const M).mul_prod ((integrable_radial (mul_pos hβ hm) 2).mono_set Ioo_subset_Ioi_self)
    apply hbnd.mono' hfme.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hfme.norm (by unfold kernel;fun_prop))).mpr
    filter_upwards [ht',hA',hq',area_reorder hk ha] with s hs hg hq'' hK
    filter_upwards [hK,ae_restrict_mem measurableSet_Ioo] with r hr hR'
    have hk' : |K s r| ≤ 1+C*R := by
      have hh := abs_sub_abs_le_abs_sub (K s r) 1
      linarith only [hh,hr,mul_le_mul_of_nonneg_left hR'.2.le hC,abs_one (α:=ℝ)]
    have hf' : exp (-β*t s) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hs)
    have hk'' : kernel 2 (β*A s) r ≤ kernel 2 (β*m) r := by
      unfold kernel
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg hβ.le) (sq_nonneg r)]
    change |f s r| ≤ M*kernel 2 (β*m) r
    unfold f M
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),
      abs_of_nonneg (radial_nonneg _ _ hR'.1.le)]
    exact mul_le_mul (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hf').trans hq'') hk'
      (abs_nonneg _) ((abs_nonneg _).trans hq''))
      hk'' (radial_nonneg _ _ hR'.1.le) (mul_nonneg ((abs_nonneg _).trans hq'') ((abs_nonneg _).trans hk'))
  unfold sectionIntegral
  apply congrArg (Cstar*·)
  calc
    _ = ∫ s, ∫ r, f s r ∂N ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        dsimp [f,reweighted,N]
        rw [←integral_const_mul]
        simp only [mul_assoc]
    _ = _ := integral_integral_swap hh

#print axioms section_swap


end MAIS.CoinLine.ParityGaussian
