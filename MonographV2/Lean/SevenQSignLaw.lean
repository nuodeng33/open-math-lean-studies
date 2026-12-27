import SevenAnchorLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set
open scoped ENNReal Interval
namespace ChapterSixVolume
noncomputable section

/-- The original uniform signed coefficient law is exactly the average
of the two q∈[0,1] directions. No symmetry of the integrand is assumed. -/
theorem seven_unit_signed_integral (f:ℝ→ℝ)
    (h₁:IntervalIntegrable f volume (-1) 0) (h₂:IntervalIntegrable f volume 0 1) :
    (∫ x, f x ∂unitLaw) =
      (1/2:ℝ)*((∫ q in (0:ℝ)..1, f q)+(∫ q in (0:ℝ)..1, f (-q))) := by
  rw [unitLaw,MeasureTheory.integral_smul_measure,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    ←intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_comp_neg]
  norm_num [ENNReal.toReal_div,smul_eq_mul]
  ring

/-- The maximizing row42 is precisely a fair sign, hence q=1. -/
theorem seven_anchor_signed_integral (f:ℝ→ℝ) :
    (∫ x, f x ∂signLaw)=(1/2:ℝ)*(f 1+f (-1)) := by
  unfold signLaw
  rw [MeasureTheory.integral_smul_measure,integral_add_measure
      (integrable_dirac (by simp)) (integrable_dirac (by simp)),integral_dirac,integral_dirac]
  norm_num [ENNReal.toReal_div,smul_eq_mul]

#print axioms seven_unit_signed_integral
#print axioms seven_anchor_signed_integral
end
end ChapterSixVolume
