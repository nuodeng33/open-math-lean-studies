import SixRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

instance : IsProbabilityMeasure sixDataLaw := by
  unfold sixDataLaw
  infer_instance

def sixCDF (t x : ℝ) : ℝ≥0∞ := sixDataLaw {z | sixRadius t z ≤ x}

theorem six_tail_meas (t x : ℝ) :
    sixDataLaw {z | x < sixRadius t z} = 1-sixCDF t x := by
  have he : {z : SixData | x < sixRadius t z} = {z | sixRadius t z ≤ x}ᶜ := by
    ext z
    simp only [mem_ofPred_eq,mem_compl_iff,not_le]
  rw [he,measure_compl (measurableSet_le (sixRadius_continuous t).measurable measurable_const)
    (measure_ne_top _ _),measure_univ,sixCDF]

/-- Exact tail integral, restricted to the actual event Z>a.
The max(a,x) inside the tail distribution retains the cut without assuming
a density function or a differentiable distribution. -/
theorem truncated_cube_layercake (t a : ℝ) :
    (∫⁻ z in {z | a < sixRadius t z}, ENNReal.ofReal ((sixRadius t z)^3) ∂sixDataLaw) =
     ENNReal.ofReal 3 * ∫⁻ x in Ioi (0:ℝ), (1-sixCDF t (max a x)) * ENNReal.ofReal (x^2) := by
  let μ := sixDataLaw.restrict {z | a<sixRadius t z}
  have hnon : 0 ≤ᵐ[μ] sixRadius t := Filter.Eventually.of_forall (sixRadius_nonneg t)
  have hm : AEMeasurable (sixRadius t) μ := (sixRadius_continuous t).measurable.aemeasurable
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul μ hnon hm (by norm_num : (0:ℝ)<3)
  have h3 (z : ℝ) : z^(3:ℝ)=z^(3:ℕ) := Real.rpow_natCast z 3
  have h2 (z : ℝ) : z^(3-1:ℝ)=z^(2:ℕ) := by
    rw [show (3-1:ℝ)=2 by norm_num]
    exact Real.rpow_natCast z 2
  simp_rw [h3,h2] at h
  calc
    _ = ENNReal.ofReal 3 * ∫⁻ x in Ioi (0:ℝ), μ {z|x<sixRadius t z} * ENNReal.ofReal (x^2) := h
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro x
      have hh : {z : SixData | x<sixRadius t z}∩{z | a<sixRadius t z} =
          {z | max a x<sixRadius t z} := by
        ext z
        simp only [mem_inter_iff,mem_ofPred_eq,max_lt_iff]
        tauto
      rw [show μ {z | x<sixRadius t z} =
          sixDataLaw ({z | x<sixRadius t z}∩{z | a<sixRadius t z}) from
          Measure.restrict_apply (measurableSet_lt measurable_const (sixRadius_continuous t).measurable),
        hh,six_tail_meas]

/-- Layercake's portion below the truncation threshold, evaluated exactly. -/
theorem truncated_lower_piece (t a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ x in Ioc (0:ℝ) a, (1-sixCDF t (max a x)) * ENNReal.ofReal (x^2)) =
      (1-sixCDF t a) * ENNReal.ofReal (a^3/3) := by
  have he : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) a),
      (1-sixCDF t (max a x))*ENNReal.ofReal (x^2) =
      (1-sixCDF t a)*ENNReal.ofReal (x^2) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    rw [max_eq_left hx.2]
  rw [lintegral_congr_ae he, lintegral_const_mul'']
  · congr 1
    have hi : IntervalIntegrable (fun x : ℝ => x^2) volume 0 a :=
      (continuous_pow 2).intervalIntegrable _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1
      (Filter.Eventually.of_forall (fun x : ℝ => sq_nonneg x))]
    rw [← intervalIntegral.integral_of_le ha, integral_pow]
    norm_num
  · exact ((continuous_pow 2).measurable.ennreal_ofReal).aemeasurable

#print axioms truncated_cube_layercake
#print axioms truncated_lower_piece
end
end ChapterSixVolume
