import SixRadius
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section

def activeRows (j : Fin 11) : Finset (Fin 11) := Finset.univ.filter (fun i => i.val ≤ j.val)
def activeSum (j : Fin 11) : ℕ := ∑ i ∈ activeRows j, (i.val+3)
def jUpper (j : Fin 11) (x : ℝ) : ℝ := 1 / x^(j.val+3)
def jLower (j : Fin 11) (x : ℝ) : ℝ :=
  if j.val=10 then 0 else 1 / x^(j.val+4)

theorem activeRow_count (j : Fin 11) : (activeRows j).card=j.val+1 := by
  fin_cases j <;> decide +kernel

theorem activeRow_sum (j : Fin 11) :
    activeSum j + 3 = ((j.val+3)*(j.val+4))/2 := by
  fin_cases j <;> decide +kernel

def largeCDF (t x : ℝ) : ℝ :=
  ∏ i : Fin 11, min 1 (t*x^(i.val+3))

theorem largeCDF_of_piece (j : Fin 11) {t x : ℝ} (hx : 1 ≤ x)
    (ht0 : 0 ≤ t) (htl : jLower j x ≤ t) (htu : t ≤ jUpper j x) :
    largeCDF t x = t^(j.val+1)*x^(activeSum j) := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrow (i : Fin 11) : min 1 (t*x^(i.val+3)) =
      if i.val≤j.val then t*x^(i.val+3) else 1 := by
    split
    next h =>
      rw [min_eq_right]
      calc
        t*x^(i.val+3) ≤ t*x^(j.val+3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) ht0
        _ ≤ 1 := (le_div_iff₀ (pow_pos hp _)).mp htu
    next h =>
      rw [min_eq_left]
      have hne : j.val≠10 := by omega
      have htl' : 1 / x^(j.val+4) ≤ t := by simpa [jLower,hne] using htl
      calc
        1 ≤ t*x^(j.val+4) := (div_le_iff₀ (pow_pos hp _)).mp htl'
        _ ≤ t*x^(i.val+3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) ht0
  unfold largeCDF
  simp_rw [hrow]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  change (∏ i ∈ activeRows j, t*x^(i.val+3)) = _
  rw [Finset.prod_mul_distrib,Finset.prod_const,activeRow_count,
      Finset.prod_pow_eq_pow_sum]
  rfl

theorem sixRadiusCDF_actual_piece (j : Fin 11) {t x : ℝ} (hx : 1 ≤ x)
    (ht : 0 < t) (htl : jLower j x ≤ t) (htu : t ≤ jUpper j x) :
    (sixDataLaw {z | sixRadius t z ≤ x}).toReal = t^(j.val+1)*x^(activeSum j) := by
  rw [sixRadiusCDF_actual_large ht hx, ENNReal.toReal_prod]
  have he (i : Fin 11) : (ENNReal.ofReal (min 1 (t*x^(i.val+3)))).toReal =
      min 1 (t*x^(i.val+3)) := ENNReal.toReal_ofReal
        (le_min zero_le_one (mul_nonneg ht.le (pow_nonneg (by linarith) _)))
  simp_rw [he]
  exact largeCDF_of_piece j hx ht.le htl htu

/-- All tails beyond the first break point vanish, as in the source integral. -/
theorem largeCDF_after_first {t x : ℝ} (hx : 1 ≤ x) (ht : 1/x^3 ≤ t) :
    largeCDF t x = 1 := by
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ht0 : 0 ≤ t := (div_nonneg zero_le_one (pow_nonneg hxp.le _)).trans ht
  unfold largeCDF
  apply Finset.prod_eq_one
  intro i _
  rw [min_eq_left]
  calc
    1 ≤ t*x^3 := (div_le_iff₀ (pow_pos hxp _)).mp ht
    _ ≤ t*x^(i.val+3) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) ht0

/-- The ordinary inner integral on each exact saturation interval. -/
theorem inner_power_piece (j : Fin 11) (x : ℝ) :
    (∫ t in (jLower j x)..(jUpper j x), t^(j.val+3)*x^(activeSum j)) =
      x^(activeSum j) * ((jUpper j x)^(j.val+4) - (jLower j x)^(j.val+4))/(j.val+4) := by
  rw [intervalIntegral.integral_mul_const,integral_pow]
  push_cast
  ring

/-- General exact integration of an inverse-power endpoint against the outer x² weight. -/
theorem inversePowerIntegral (e k n : ℕ) (h : (e:ℝ)+2-(k:ℝ)*(n:ℝ) < -1) :
    (∫ x in Ioi (1:ℝ), x^(e+2)*(1/x^k)^n) =
      1 / ((k:ℝ)*(n:ℝ)-(e:ℝ)-3) := by
  have he : EqOn (fun x : ℝ => x^(e+2)*(1/x^k)^n)
      (fun x : ℝ => x^((e:ℝ)+2-(k:ℝ)*(n:ℝ))) (Ioi 1) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    change x^(e+2)*(1/x^k)^n = x^((e:ℝ)+2-(k:ℝ)*(n:ℝ))
    rw [← Real.rpow_natCast x (e+2), one_div, inv_pow, ← pow_mul,
      ← Real.rpow_natCast x (k*n), ← Real.rpow_neg hx0.le,
      ← Real.rpow_add hx0]
    push_cast
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow]
  rw [show (e:ℝ)+2-(k:ℝ)*(n:ℝ)+1 = -((k:ℝ)*(n:ℝ)-(e:ℝ)-3) by ring, div_neg]
  ring

#print axioms largeCDF_of_piece
#print axioms sixRadiusCDF_actual_piece
#print axioms inner_power_piece
end
end ChapterSixVolume
