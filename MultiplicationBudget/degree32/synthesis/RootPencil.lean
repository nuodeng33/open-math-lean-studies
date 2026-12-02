import MatrixCertificates.Degree31BoundaryCube
import MatrixCertificates.MultiplicationScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MF25.RootPencil
open Polynomial MultiplicationBudget

noncomputable section

/-- The product form belongs to the certified cube around X^32 + X^31. -/
theorem normalized_tail (e : ℝ[X]) (hd : e.natDegree ≤ 30)
    (small : ∀ j : ℕ, |e.coeff j| ≤ (1:ℝ)/2^39) :
    Computes (inputs ℝ) 6 ((X+1)*(X^31+e)) := by
  have dx : (X+1 : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (by simp)
  have de : (X^31+e : ℝ[X]).natDegree ≤ 31 :=
    (natDegree_add_le ..).trans (max_le (by simp) (by omega))
  apply six_products_near_degree31_boundary
  · exact (natDegree_mul_le ..).trans (by omega)
  intro i
  have he : (X+1)*(X^31+e) = (X^32+X^31)+(X*e+e) := by ring
  rw [he]
  simp only [coeff_add, sub_add_cancel_left, abs_neg]
  cases jh : i.val with
  | zero =>
    rw [coeff_X_mul_zero,zero_add]
    exact (small 0).trans (by norm_num)
  | succ j =>
    rw [coeff_X_mul]
    exact (abs_add_le ..).trans (by linarith [small j, small (j+1)])

/-- Explicit tail certificate for a moving root -d. The hypothesis uses
    the coefficients of the fixed monic factor X^31+q. -/
theorem pencil_tail (q : ℝ[X]) (hq : q.natDegree ≤ 30) (d : ℝ) (hd : d ≠ 0)
    (small : ∀ j ≤ 30, |q.coeff j * d^j / d^31| ≤ (1:ℝ)/2^39) :
    Computes (inputs ℝ) 6 ((X+C d)*(X^31+q)) := by
  let e : ℝ[X] := (d⁻¹)^31 • q.comp (C d * X)
  have he (j : ℕ) : e.coeff j = q.coeff j * d^j / d^31 := by
    simp only [e, coeff_smul, smul_eq_mul, comp_C_mul_X_coeff, inv_pow, div_eq_mul_inv]
    ring
  have hedeg : e.natDegree ≤ 30 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [he, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j)]
    simp
  have hes (j : ℕ) : |e.coeff j| ≤ (1:ℝ)/2^39 := by
    by_cases hj : j ≤ 30
    · simpa only [he] using small j hj
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : e.natDegree < j)]
      norm_num
  have scaled := ((normalized_tail e hedeg hes).rescaleInput d⁻¹).scaleOutput (d^32)
  have right : e.comp (C d⁻¹ * X) = d⁻¹^31 • q := by
    ext j
    simp only [comp_C_mul_X_coeff, he, coeff_smul, smul_eq_mul, inv_pow]
    field_simp
  have unit : C d * C d⁻¹ = (1:ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ hd, C_1]
  convert scaled using 1
  simp only [smul_eq_C_mul, map_pow, mul_comp, add_comp, X_comp, one_comp, pow_comp, right]
  calc
    (X + C d) * (X ^ 31 + q) =
      (C d * C d⁻¹)^32 * X^32 + C d*(C d*C d⁻¹)^31*X^31 +
        (C d*C d⁻¹)^32*X*q + C d*(C d*C d⁻¹)^31*q := by rw [unit]; ring
    _ = _ := by ring

#print axioms normalized_tail
#print axioms pencil_tail

end
end MF25.RootPencil
