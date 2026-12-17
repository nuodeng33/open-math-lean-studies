module

public import CompressionMark

@[expose] public section

/-! The full physical determinant is the actual determinant of Euler's
operator on polynomials of degree <m, not the limit of the proper minors. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def eulerNodal {m : ℕ} (c : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal c * nodalDerivative c + 1

theorem eulerNodal_transport {m : ℕ} (c : Fin m → ℝ) (hc : Function.Injective c) :
    eulerNodal c * vandermonde c =
      vandermonde c * diagonal (fun j : Fin m => (j.val : ℝ)+1) := by
  ext i j : 1
  simp only [eulerNodal,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_diagonal]
  have H := congrFun (nodalDerivative_mulVec_samples c hc
    (p := (X : ℝ[X]) ^ j.val) (by
      rw [Polynomial.degree_X_pow,Fintype.card_fin]
      exact_mod_cast j.isLt)) i
  change (∑ t : Fin m, nodalDerivative c i t * ((X : ℝ[X]) ^ j.val).eval (c t)) = _ at H
  simp only [Polynomial.eval_pow,Polynomial.eval_X] at H
  rw [Matrix.mul_assoc,Matrix.diagonal_mul]
  simp only [Matrix.vandermonde_apply,Matrix.mul_apply]
  rw [H]
  simp only [samples,Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  by_cases h : j.val = 0
  · simp [h]
  · have hs : j.val-1+1 = j.val := by omega
    rw [show c i ^ j.val = c i ^ (j.val-1) * c i by rw [← pow_succ,hs]]
    ring

theorem eulerNodal_det {m : ℕ} (c : Fin m → ℝ) (hc : Function.Injective c) :
    (eulerNodal c).det = (Nat.factorial m : ℝ) := by
  have H := congrArg Matrix.det (eulerNodal_transport c hc)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm (vandermonde c).det] at H
  have HE := mul_right_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hc) H
  rw [HE]
  clear HE H hc c
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ,Nat.cast_mul]
    simp only [Fin.coe_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring

theorem eulerNodal_similarity {m : ℕ} (c : Fin m → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) :
    eulerNodal c = diagonal (baryDenom c) * (diagonal c * physicalK c) *
      diagonal (fun i => (baryDenom c i)⁻¹) := by
  unfold eulerNodal
  rw [nodalDerivative_diagonal_similarity c hc]
  ext i j : 1
  simp only [physicalK,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    field_simp [hn i,baryDenom_ne c hc i]
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,mul_assoc,mul_left_comm]

theorem physicalK_det {m : ℕ} (c : Fin m → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) :
    (physicalK c).det = (Nat.factorial m : ℝ)/(∏ i, c i) := by
  have HD := congrArg Matrix.det (eulerNodal_similarity c hc hn)
  rw [eulerNodal_det c hc,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_diagonal,Matrix.det_diagonal,Matrix.det_diagonal,Finset.prod_inv_distrib] at HD
  have hS : ∏ i, baryDenom c i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => baryDenom_ne c hc i)
  have hC : ∏ i, c i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  field_simp [hS] at HD
  exact (eq_div_iff hC).mpr (by linear_combination -HD)

#print axioms IE28.physicalK_det

end
end IE28
