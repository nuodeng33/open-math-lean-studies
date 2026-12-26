import SixMomentIntegral
import SixOuterTotal
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000

theorem largeCDF_nonneg {t x : ℝ} (ht : 0≤t) (hx : 0≤x) : 0≤largeCDF t x := by
  unfold largeCDF
  exact Finset.prod_nonneg fun i _=>le_min zero_le_one (mul_nonneg ht (pow_nonneg hx _))

theorem largeCDF_le_one {t x : ℝ} (ht : 0≤t) (hx : 0≤x) : largeCDF t x≤1 := by
  unfold largeCDF
  calc
    _ ≤ ∏ i : Fin 11, (1:ℝ) := Finset.prod_le_prod₀
      (fun i _=>le_min zero_le_one (mul_nonneg ht (pow_nonneg hx _)))
      (fun i _=>min_le_left _ _)
    _ = 1 := Finset.prod_const_one

theorem outerTerm_eq {x : ℝ} (hx : 1<x) :
    x^2 * (∫ t in (0:ℝ)..(1:ℝ), t^2*(1-largeCDF t x)) = outerTerm x := by
  rw [largeCDF_tail_inner hx.le]
  unfold outerTerm
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    unfold outerUpper outerLower jUpper jLower
    by_cases h : j.val=10
    · simp [h,pow_add]; ring
    · simp [h,pow_add]; ring

theorem outerTerm_nonneg {x : ℝ} (hx : 1<x) : 0≤outerTerm x := by
  rw [←outerTerm_eq hx]
  apply mul_nonneg (sq_nonneg _)
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (largeCDF_le_one ht.1 (by linarith)))

/-- Actual nonnegative tail integral, swapped from t to x. The
integrand is the real conditional CDF, not an algebraic stand-in. -/
theorem sixTailSwap :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ x in Ioi (1:ℝ),
      ENNReal.ofReal (x^2*t^2*(1-largeCDF t x))) =
      ENNReal.ofReal ((876869381/2164322160-1/3)/3) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let ν := volume.restrict (Ioi (1:ℝ))
  let f := fun t x:ℝ=>ENNReal.ofReal (x^2*t^2*(1-largeCDF t x))
  have hmeas : Measurable (Function.uncurry f) := by
    unfold f largeCDF
    fun_prop
  change ∫⁻ t, ∫⁻ x, f t x ∂ν ∂μ = _
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have he : ∀ᵐ x ∂ν, (∫⁻ t, f t x ∂μ)=ENNReal.ofReal (outerTerm x) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hxp : 1<x:=hx
    have hi : IntervalIntegrable (fun t:ℝ=>x^2*t^2*(1-largeCDF t x)) volume 0 1 := by
      exact ((continuous_const.mul (continuous_pow 2)).mul (continuous_const.sub (largeCDF_continuous x))).intervalIntegrable _ _
    have hn : ∀ᵐ t ∂μ, 0≤x^2*t^2*(1-largeCDF t x) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sub_nonneg.mpr (largeCDF_le_one ht.1.le (by linarith)))
    change (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (x^2*t^2*(1-largeCDF t x)))=_
    rw [←ofReal_integral_eq_lintegral_ofReal hi.1 hn,
      ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,outerTerm_eq hxp]
  rw [lintegral_congr_ae he,←ofReal_integral_eq_lintegral_ofReal outerTerm_integrable]
  · rw [outerTerm_integral]
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact outerTerm_nonneg hx

#print axioms sixTailSwap
end
end ChapterSixVolume
