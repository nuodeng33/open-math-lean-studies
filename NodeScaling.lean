module

public import SplitPolynomialChart

@[expose] public section

/-! Exact scaling law used in the scaled §2.1 chart and the eventual
normalization of a physical collocation obstruction. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inverse_scale_diff (s a b : ℝ) :
    (s*a - s*b)⁻¹ = s⁻¹ * (a-b)⁻¹ := by
  rw [← mul_sub]
  by_cases hs : s = 0
  · simp [hs]
  · by_cases hab : a-b = 0
    · simp [hab]
    · field_simp

theorem ordinaryL_scale (c : ι → ℝ) (s : ℝ) :
    ordinaryL (fun i => s*c i) = s⁻¹ • ordinaryL c := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    rw [Matrix.smul_apply, ordinaryL_diag_all, ordinaryL_diag_all, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => inverse_scale_diff _ _ _)
  · simp [ordinaryL, h, Matrix.smul_apply, inverse_scale_diff, smul_eq_mul]

theorem physicalK_scale (c : ι → ℝ) (s : ℝ) :
    physicalK (fun i => s*c i) = s⁻¹ • physicalK c := by
  unfold physicalK
  rw [ordinaryL_scale, smul_add, ← Matrix.diagonal_smul]
  congr 2
  funext i
  simpa only [mul_zero,sub_zero,Pi.smul_apply,smul_eq_mul] using inverse_scale_diff s (c i) 0

theorem plusCoefficient_scale (A : Matrix ι ι ℝ) (s : ℝ) (j : ℕ) :
    plusCoefficient (s • A) j = s ^ j * plusCoefficient A j := by
  have H (B : Matrix ι ι ℝ) : plusCoefficient B j = (-B).charpolyRev.coeff j := by
    unfold plusCoefficient
    have hh : (-B).map (C : ℝ →+* ℝ[X]) = -(B.map C) := by
      ext i k : 1
      simp [Matrix.map_apply]
    rw [Matrix.charpolyRev, hh, smul_neg, sub_neg_eq_add]
    rfl
  rw [H,H, ← smul_neg, coeff_rev_smul, mul_comm]

theorem ordinary_scaled_distant_matrix (c d : ι → ℝ) (e t : ℝ) (ht : t ≠ 0) :
    diagonal (distantWeights d e) * ordinaryL (distantNodes c t) =
      t • (diagonal (distantWeights d e) * ordinaryL (distantNodes (fun i => t*c i) 1)) := by
  have h : distantNodes (fun i => t*c i) 1 = fun i => t * distantNodes c t i := by
    funext i
    cases i <;> simp [distantNodes, ht]
  rw [h, ordinaryL_scale, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]

theorem ordinary_scaled_distant_coefficient (c d : ι → ℝ) (e t : ℝ) (ht : t ≠ 0) (j : ℕ) :
    plusCoefficient (diagonal (distantWeights d e) * ordinaryL (distantNodes c t)) j =
      t^j * plusCoefficient (diagonal (distantWeights d e) *
        ordinaryL (distantNodes (fun i => t*c i) 1)) j := by
  rw [ordinary_scaled_distant_matrix c d e t ht, plusCoefficient_scale]

#print axioms IE28.ordinary_scaled_distant_coefficient
#print axioms IE28.physicalK_scale

end
end IE28
