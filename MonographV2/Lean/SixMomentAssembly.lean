import SixBadRegion
import SixLayercakeSplit
import SixTailSwap
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000

def smallTerm (t : ℝ) : ℝ := 1-(3/182)*t^11-(179/182)*t^11*(t^(2/3:ℝ))^182

def tailTerm (t : ℝ) : ℝ≥0∞ := ∫⁻ x in Ioi (1:ℝ), ENNReal.ofReal (x^2*(1-largeCDF t x))

theorem sixMomentKernel_parts {t : ℝ} (ht : 0<t) (ht1 : t≤1) : sixMomentKernel t = ENNReal.ofReal (smallTerm t)+ENNReal.ofReal 3*tailTerm t := by
  let a := t^(2/3:ℝ)
  have ha : 0≤a := Real.rpow_nonneg ht.le _
  have ha1 : a≤1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hu : Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi,mem_union,mem_Ioc]; constructor
    · intro hx; by_cases h:x≤1
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (h|h); exact h.1; linarith
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]; intro x hx hy; exact (not_lt_of_ge hx.2) hy
  unfold sixMomentKernel
  rw [truncated_cube_layercake,hu,lintegral_union measurableSet_Ioi hd,mul_add,small_layercake_piece ht ht1 ha ha1]
  change ENNReal.ofReal (smallTerm t)+ENNReal.ofReal 3*(∫⁻ x in Ioi 1, (1-sixCDF t (max a x))*ENNReal.ofReal (x^2)) = _
  congr 2
  unfold tailTerm
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx1 : 1<x:=hx
  rw [max_eq_right (ha1.trans hx1.le)]
  unfold sixCDF
  rw [sixRadiusCDF_actual_large ht hx1.le,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => le_min zero_le_one (mul_nonneg ht.le (pow_nonneg (by linarith : 0≤x) _))),
    ← ENNReal.ofReal_one]
  change (ENNReal.ofReal 1 - ENNReal.ofReal (largeCDF t x)) * ENNReal.ofReal (x^2) = _
  have hx0 : 0 ≤ x := by linarith
  rw [← ENNReal.ofReal_sub _ (largeCDF_nonneg ht.le hx0), mul_comm,
    ← ENNReal.ofReal_mul (sq_nonneg _)]

theorem smallTerm_nonneg {t : ℝ} (ht : 0≤t) (ht1 : t≤1) : 0≤smallTerm t := by
  have ha := Real.rpow_nonneg ht (2/3:ℝ)
  have ha1 := Real.rpow_le_one ht ht1 (by norm_num : 0≤(2/3:ℝ))
  have h1 : t^11≤1 := pow_le_one₀ ht ht1
  have h2 : (t^(2/3:ℝ))^182≤1 := pow_le_one₀ ha ha1
  have h3 : t^11*(t^(2/3:ℝ))^182≤1 := by
    calc _ ≤ 1*1 := mul_le_mul h1 h2 (pow_nonneg ha _) zero_le_one
         _ = 1 := one_mul _
  unfold smallTerm
  nlinarith

theorem smallTerm_weighted : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (t^2*smallTerm t)) = ENNReal.ofReal (1/3-3/(182*14)-179*3/(182*406)) := by
  have hi : IntervalIntegrable (fun t:ℝ=>t^2*smallTerm t) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold smallTerm
    exact (continuous_pow 2).mul ((continuous_const.sub (continuous_const.mul (continuous_pow 11))).sub ((continuous_const.mul (continuous_pow 11)).mul ((Real.continuous_rpow_const (by norm_num : 0≤(2/3:ℝ))).pow 182)))
  rw [←ofReal_integral_eq_lintegral_ofReal hi.1, ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  · exact congrArg ENNReal.ofReal smallMoment_integral
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact mul_nonneg (sq_nonneg _) (smallTerm_nonneg ht.1.le ht.2)

theorem tailTerm_measurable : Measurable tailTerm := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2^2 * (1 - largeCDF p.1 p.2))) := by
    unfold largeCDF
    fun_prop
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioi (1:ℝ)))

theorem tailTerm_weighted : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (t^2)*tailTerm t) = ENNReal.ofReal ((876869381/2164322160-1/3)/3) := by
  rw [←sixTailSwap]
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  unfold tailTerm
  rw [←lintegral_const_mul'' _ ((by unfold largeCDF; fun_prop : Measurable (fun x:ℝ=>ENNReal.ofReal (x^2*(1-largeCDF t x)))).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; ring

#print axioms sixMomentKernel_parts
#print axioms smallTerm_weighted
#print axioms tailTerm_weighted

theorem sixMomentKernel_weighted : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (t^2)*sixMomentKernel t) = ENNReal.ofReal (876869381/2164322160-3/(182*14)-179*3/(182*406)) := by
  have he : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ENNReal.ofReal (t^2)*sixMomentKernel t = ENNReal.ofReal (t^2*smallTerm t)+ENNReal.ofReal 3*(ENNReal.ofReal (t^2)*tailTerm t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    rw [sixMomentKernel_parts ht.1 ht.2,mul_add,←ENNReal.ofReal_mul (sq_nonneg _)]
    ac_rfl
  have ht : Measurable (fun t : ℝ => ENNReal.ofReal (t^2) * tailTerm t) :=
    (show Measurable (fun t:ℝ => ENNReal.ofReal (t^2)) by fun_prop).mul tailTerm_measurable
  rw [lintegral_congr_ae he,lintegral_add_left (by unfold smallTerm; fun_prop : Measurable (fun t:ℝ=>ENNReal.ofReal (t^2*smallTerm t))),lintegral_const_mul _ ht,smallTerm_weighted,tailTerm_weighted]
  rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),←ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1; ring

theorem sixBadRegion_exact_probability_bound : sixRegionLaw sixBadRegion ≤ ENNReal.ofReal (170783434253371/6578477405660160000:ℝ) := by
  apply sixBadRegion_probability.trans_eq
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,sixMomentKernel_weighted,←ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num

theorem sixBadRegion_probability_strict : sixRegionLaw sixBadRegion < ENNReal.ofReal (25961/1000000000:ℝ) := by
  refine sixBadRegion_exact_probability_bound.trans_lt ?_
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
#print axioms sixBadRegion_probability_strict
end
end ChapterSixVolume
