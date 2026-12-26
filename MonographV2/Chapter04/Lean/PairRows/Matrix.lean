module

public import PairRows.Columns

/-! The 16-row recovery matrix is upper triangular and has determinant one for every input. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial Matrix
noncomputable section

def matrix (p : Base) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j => (col p j).coeff (exponent i)

def observe (Y : ℝ[X]) : Full := fun i => Y.coeff (exponent i)

def readAll (p : Base) (Y : ℝ[X]) : Full := (matrix p)⁻¹ *ᵥ observe Y

def emit (p : Base) (v : Full) := ∑ i, C (v i)*col p i

theorem matrix_upper (p : Base) : (matrix p).IsUpperTriangular := by
  intro i j hij
  exact coeff_eq_zero_of_natDegree_lt ((col_top p j).2.trans_lt (exponent_strict hij))

theorem matrix_diag (p : Base) (i : Fin 16) : matrix p i i = 1 := by
  change (col p i).coeff (exponent i) = 1
  have h := (col_top p i).1.coeff_natDegree
  rwa [(col_top p i).2] at h

theorem matrix_det (p : Base) : (matrix p).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (matrix_upper p)]
  simp [matrix_diag]

lemma observe_emit (p : Base) (v : Full) : observe (emit p v) = matrix p *ᵥ v := by
  funext i
  simp only [observe,emit,finsetSum_coeff,coeff_C_mul,matrix,Matrix.mulVec,dotProduct,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm ..

theorem read_emit (p : Base) (v : Full) : readAll p (emit p v) = v := by
  rw [readAll,observe_emit,mulVec_mulVec,nonsing_inv_mul _ (by simp [matrix_det]),one_mulVec]

theorem view_read (p : Base) (Y : ℝ[X]) : observe (emit p (readAll p Y)) = observe Y := by
  rw [readAll,observe_emit,mulVec_mulVec,mul_nonsing_inv _ (by simp [matrix_det]),one_mulVec]

end
end MultiplicationBudget.ABCCommon
