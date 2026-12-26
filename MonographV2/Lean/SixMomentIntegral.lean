import SixMomentPieces
import SixLayercake

open Set MeasureTheory
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section

theorem jLower_nonneg (j:Fin 11) {x:ℝ} (hx:1≤x) : 0≤jLower j x := by
  unfold jLower
  split
  · norm_num
  · positivity

theorem jLower_le_upper (j:Fin 11) {x:ℝ} (hx:1≤x) : jLower j x ≤ jUpper j x := by
  unfold jLower jUpper
  have hp : 0<x := by linarith
  split
  · positivity
  · exact div_le_div_of_nonneg_left zero_le_one (pow_pos hp _)
      (pow_le_pow_right₀ hx (by omega))

theorem largeCDF_continuous (x : ℝ) : Continuous (fun t => largeCDF t x) := by
  unfold largeCDF
  fun_prop

theorem largeCDF_middle_integral (j : Fin 11) {x : ℝ} (hx : 1≤x) :
    (∫ t in (jLower j x)..(jUpper j x), t^2*largeCDF t x) =
      x^(activeSum j) * ((jUpper j x)^(j.val+4) - (jLower j x)^(j.val+4))/(j.val+4) := by
  rw [← inner_power_piece j x]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (jLower_le_upper j hx)] at ht
  change t^2*largeCDF t x = t^(j.val+3)*x^(activeSum j)
  rw [largeCDF_of_piece j hx ((jLower_nonneg j hx).trans ht.1) ht.1 ht.2]
  rw [← mul_assoc,← pow_add]
  congr 2
  omega

def pieceBounds (x : ℝ) (n : ℕ) : ℝ :=
  if n<11 then 1/x^(n+3) else 0

theorem pieceBounds_upper (x : ℝ) (j : Fin 11) :
    pieceBounds x j.val = jUpper j x := by simp [pieceBounds,jUpper,j.isLt]

theorem pieceBounds_lower (x : ℝ) (j : Fin 11) :
    pieceBounds x (j.val+1) = jLower j x := by
  unfold pieceBounds jLower
  by_cases hj : j.val=10
  · rw [hj]
    norm_num
  · rw [ite_eq_right hj,ite_eq_left (by omega : j.val+1<11)]

/-- Exact partition of the actual conditional CDF integral at all ten breakpoints. -/
theorem largeCDF_integral_partition {x : ℝ} (hx : 1≤x) :
    (∫ t in (0:ℝ)..(1/x^3), t^2*largeCDF t x) =
       ∑ j : Fin 11, x^(activeSum j) *
         ((jUpper j x)^(j.val+4) - (jLower j x)^(j.val+4))/(j.val+4) := by
  let f := fun t : ℝ => t^2*largeCDF t x
  have hc : Continuous f := (continuous_pow 2).mul (largeCDF_continuous x)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=pieceBounds x) (n:=11)
    (f:=f) (μ:=volume) (fun k _=>hc.intervalIntegrable _ _)
  have he : (∑ j : Fin 11, ∫ t in (jUpper j x)..(jLower j x), f t) =
      ∫ t in (1/x^3)..(0:ℝ), f t := by
    simp_rw [←pieceBounds_upper,←pieceBounds_lower]
    rw [Fin.sum_univ_eq_sum_range (fun k=>∫ t in (pieceBounds x k)..(pieceBounds x (k+1)),f t)]
    simpa [pieceBounds] using hsum
  rw [intervalIntegral.integral_symm (a:=0) (b:=1/x^3)] at he
  have hh : (∑ j : Fin 11, (∫ t in (jLower j x)..(jUpper j x), f t)) =
     ∫ t in (0:ℝ)..(1/x^3),f t := by
    have h' := congrArg Neg.neg he
    rw [neg_neg,← Finset.sum_neg_distrib] at h'
    simp_rw [← intervalIntegral.integral_symm (a:=jUpper _ x)] at h'
    exact h'
  rw [← hh]
  apply Finset.sum_congr rfl
  intro j _
  exact largeCDF_middle_integral j hx

theorem largeCDF_tail_inner {x : ℝ} (hx : 1≤x) :
    (∫ t in (0:ℝ)..(1:ℝ), t^2*(1-largeCDF t x)) =
    (1/x^3)^3/3 - ∑ j : Fin 11, x^(activeSum j) *
      ((jUpper j x)^(j.val+4) - (jLower j x)^(j.val+4))/(j.val+4) := by
  let a := 1/x^3
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hp : 0<x := by linarith
    exact (div_le_one (pow_pos hp _)).mpr (one_le_pow₀ hx)
  let f := fun t : ℝ => t^2*(1-largeCDF t x)
  have hf : Continuous f := (continuous_pow 2).mul (continuous_const.sub (largeCDF_continuous x))
  have htail : ∫ t in a..(1:ℝ), f t = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha1] at ht
    dsimp [f]
    rw [largeCDF_after_first hx ht.1,sub_self,mul_zero]
  change (∫ t in (0:ℝ)..(1:ℝ), f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
    (hf.intervalIntegrable a 1),htail,add_zero]
  change (∫ t in (0:ℝ)..a, t^2*(1-largeCDF t x)) = _
  simp only [mul_sub,mul_one]
  have h1 : IntervalIntegrable (fun t : ℝ=>t^2) volume 0 a := (continuous_pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ=>t^2*largeCDF t x) volume 0 a := ((continuous_pow 2).mul (largeCDF_continuous x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2,
    integral_pow,largeCDF_integral_partition hx]
  norm_num [a]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms largeCDF_integral_partition
#print axioms largeCDF_tail_inner
end
end ChapterSixVolume
