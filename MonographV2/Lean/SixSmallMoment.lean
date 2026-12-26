import SixLayercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Set MeasureTheory
open scoped ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000

/-- Exact small-CDF interval correction, independent of the infinite tail. -/
theorem smallMoment (t a : ℝ) :
    3*(a^3/3*(1-t^11*a^179) +
      (∫ x in a..(1:ℝ), x^2*(1-t^11*x^179))) =
      1-(3/182)*t^11-(179/182)*t^11*a^182 := by
  have h1 : IntervalIntegrable (fun x : ℝ=>x^2) volume a 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ=> t^11*x^181) volume a 1 :=
    (continuous_const.mul (continuous_pow 181)).intervalIntegrable _ _
  have he : (fun x : ℝ=>x^2*(1-t^11*x^179)) = fun x=>x^2-t^11*x^181 := by
    funext x
    rw [mul_sub,mul_one,show (181:ℕ)=2+179 from rfl,pow_add]
    ac_rfl
  rw [he,intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  norm_num
  ring

/-- Weighting by the exact t² Jacobian of the two high odd rows gives
both published truncation corrections; the fractional exponent is
kept in the real power, not rounded. -/
theorem smallMoment_integral :
    (∫ t in (0:ℝ)..(1:ℝ), t^2*(1-(3/182)*t^11-
       (179/182)*t^11*(t^(2/3:ℝ))^182)) =
       1/3-3/(182*14)-179*3/(182*406) := by
  have hf : EqOn (fun t : ℝ => t^2*(1-(3/182)*t^11-
      (179/182)*t^11*(t^(2/3:ℝ))^182))
     (fun t => t^2-(3/182)*t^13-(179/182)*t^(403/3:ℝ)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have hn : 0≤t := ht.1
    have h1 : (t^(2/3:ℝ))^182=t^(364/3:ℝ) := by
      rw [← Real.rpow_natCast (t^(2/3:ℝ)) 182,← Real.rpow_mul hn]
      norm_num
    change t^2*(1-(3/182)*t^11-(179/182)*t^11*(t^(2/3:ℝ))^182) = t^2-(3/182)*t^13-(179/182)*t^(403/3:ℝ)
    rw [h1]
    have h₂ : t^2*t^11=t^13 := by ring
    have h₃ : t^13*t^(364/3:ℝ)=t^(403/3:ℝ) := by
      rw [← Real.rpow_natCast t 13,← Real.rpow_add' hn (by norm_num)]
      norm_num
    rw [mul_sub,mul_sub,mul_one]
    calc
      _ = t^2-(3/182)*(t^2*t^11)-(179/182)*(t^2*t^11)*t^(364/3:ℝ) := by ring
      _ = _ := by rw [h₂,mul_assoc,h₃]
  rw [intervalIntegral.integral_congr hf]
  have h1 : IntervalIntegrable (fun t:ℝ=>t^2) volume 0 1 := (continuous_pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t:ℝ=>(3/182)*t^13) volume 0 1 := (continuous_const.mul (continuous_pow 13)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t:ℝ=>(179/182)*t^(403/3:ℝ)) volume 0 1 :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (h1.sub h2) h3,intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,integral_rpow (Or.inl (by norm_num : -1 < (403/3:ℝ)))]
  norm_num [Real.zero_rpow,Real.one_rpow]

#print axioms smallMoment
#print axioms smallMoment_integral
end
end ChapterSixVolume
