module

public import CompressionWeights

@[expose] public section

/-! Exact target coefficient equations and converse for the actual
normalized physical compressed system. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

theorem plusCoefficient_of_one {m : ℕ} (j : ℕ) :
    plusCoefficient (1 : Matrix (Fin m) (Fin m) ℝ) j = (m.choose j : ℝ) := by
  have H : 1+(X : ℝ[X]) • polyLift (1 : Matrix (Fin m) (Fin m) ℝ) =
      diagonal (fun _ : Fin m => (1+X : ℝ[X])) := by
    rw [map_one]
    ext i k : 1
    by_cases h : i = k <;> simp [h,Matrix.add_apply,Matrix.smul_apply]
  unfold plusCoefficient
  rw [H,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Polynomial.coeff_one_add_X_pow]

theorem charpoly_of_one {m : ℕ} : (1 : Matrix (Fin m) (Fin m) ℝ).charpoly = (X-1)^m := by
  rw [← Matrix.diagonal_one,Matrix.charpoly_diagonal]
  simp

theorem charpoly_coeffs_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    A.charpoly = B.charpoly ↔ ∀ j ≤ m, plusCoefficient A j = plusCoefficient B j := by
  refine ⟨fun h j _ => plusCoefficient_eq_of_charpoly h j,?_⟩
  intro h
  have F (Q : Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
      plusCoefficient Q j = (-1 : ℝ)^j * Q.charpolyRev.coeff j := by
    have H : plusCoefficient Q j = (-Q).charpolyRev.coeff j := by
      unfold plusCoefficient
      have hh : (-Q).map (C : ℝ →+* ℝ[X]) = -(Q.map C) := by
        ext i k : 1
        simp [Matrix.map_apply]
      rw [Matrix.charpolyRev, hh, smul_neg, sub_neg_eq_add]
      rfl
    rw [H, ← neg_one_smul ℝ Q, coeff_rev_smul, mul_comm]
  ext j
  by_cases hj : j ≤ m
  · have H := h (m-j) (Nat.sub_le _ _)
    rw [F,F,← Matrix.reverse_charpoly,← Matrix.reverse_charpoly,
      Polynomial.coeff_reverse,Polynomial.coeff_reverse,Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Polynomial.revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hj] at H
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) H
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := B.charpoly) (by
      rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; omega)]

theorem physical_unity_spectrum_of_coefficients {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ j ≤ m, plusCoefficient A j = (m.choose j : ℝ)) :
    A.charpoly = (X-1)^m := by
  rw [← charpoly_of_one]
  apply (charpoly_coeffs_iff A 1).mpr
  intro j hj
  rw [h j hj,plusCoefficient_of_one]

theorem physical_unity_spectrum_coefficients {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (h : A.charpoly = (X-1)^m) (j : ℕ) :
    plusCoefficient A j = (m.choose j : ℝ) := by
  rw [← charpoly_of_one] at h
  rw [plusCoefficient_eq_of_charpoly h j,plusCoefficient_of_one]

#print axioms IE28.physical_unity_spectrum_of_coefficients

end
end IE28
