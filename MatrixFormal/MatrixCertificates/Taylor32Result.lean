import MatrixCertificates.Taylor32Cube
import MatrixCertificates.Taylor32Target
import MatrixCertificates.MultiplicationCubicTail

namespace MultiplicationBudget.Taylor32
open Polynomial
open private MultiplicationBudget.CubicTail.affine_input from MatrixCertificates.MultiplicationCubicTail

theorem normalized_six : Computes (inputs ℝ) 6 normalized :=
  covers normalized normalized_degree normalized_near

theorem six_products : Computes (inputs ℝ) 6 expPoly := by
  let a : ℝ := 1/24
  let b : ℝ := 24^32 / (Nat.factorial 32 : ℝ)
  have inverse : (C 24 * X - 1 : ℝ[X]).comp (C a*X+C a) = X := by
    simp only [sub_comp,mul_comp,C_comp,X_comp,one_comp,mul_add,← mul_assoc,← C_mul]
    norm_num [a]
  have undo : b • normalized.comp (C a*X+C a) = expPoly := by
    simp only [normalized,smul_eq_C_mul,mul_comp,C_comp,comp_assoc,inverse,comp_X,
      ← mul_assoc,← C_mul]
    norm_num [b]
  exact undo ▸ (MultiplicationBudget.CubicTail.affine_input normalized_six a a).scaleOutput b

end MultiplicationBudget.Taylor32

#print axioms MultiplicationBudget.Taylor32.six_products
