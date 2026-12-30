import KSFullSpin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace KSFull
open Finset NineTable

/-- Fraction-free Schur formula. Singular A is included. -/
theorem schur {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) (C : Matrix (Fin n) (Fin m) ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) :
    A.det^n * (Matrix.fromBlocks A B C D).det =
      A.det * (A.det • D - C * A.adjugate * B).det := by
  let U := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ)
     (0 : Matrix (Fin m) (Fin n) ℤ) (-(C * A.adjugate)) (A.det • (1 : Matrix (Fin n) (Fin n) ℤ))
  have hu : U.det = A.det ^ n := by
    simp only [U, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, one_mul, mul_one]
  rw [← hu,← Matrix.det_mul]
  have he : U * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (A.det • D - C * A.adjugate * B) := by
    simp only [U,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,add_zero,
       Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.adjugate_mul,
       Matrix.mul_smul,Matrix.mul_one,add_neg_cancel,sub_eq_add_neg,add_comm]
  rw [he, Matrix.det_fromBlocks_zero₂₁]

abbrev Q4 := Matrix R R ℤ

def arr (a b c d : Vec4) : Q4 := Matrix.of ![entry a,entry b,entry c,entry d]

theorem detArr (a b c d : Vec4) :
    (arr a b c d).det = det a b c d := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    Fin.succAbove,arr,entry,det]
  ring

theorem atReplace (v : Vec4) (x : ℤ) (i j : R) :
    entry (replace v i x) j = if j = i then x else entry v j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem colArr (a b c d : Affine) (i : I) :
    (arr a.t b.t c.t d.t).updateCol i.2 (fun k => (arr a.x b.x c.x d.x) k i.1) =
      arr (replace a.t i.2 (entry a.x i.1)) (replace b.t i.2 (entry b.x i.1))
          (replace c.t i.2 (entry c.x i.1)) (replace d.t i.2 (entry d.x i.1)) := by
  ext l j
  rw [Matrix.updateCol_apply]
  fin_cases l <;> exact (atReplace _ _ _ _).symm

end KSFull
