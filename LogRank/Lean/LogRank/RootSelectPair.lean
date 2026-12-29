module

public import LogRank.RootSelectSize

/-! Across two different ambient spaces, the same nonzero multiplicities are read by squared matrix entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype J] {M : Matrix I I ℝ} {N : Matrix J J ℝ}
  {B : Matrix I J ℝ}
variable (V : StatePick.View M) (W : StatePick.View N)

theorem rows_diag (h : B*Bᵀ = diagonal V.d) (i : I) :
    ∑ j, (B i j)^2 = V.d i := by
  simpa only [Matrix.mul_apply,transpose_apply,diagonal_apply_eq,sq]
    using congrArg (fun A : Matrix I I ℝ => A i i) h

theorem row_weight (h : B*Bᵀ = diagonal V.d) (i : I) :
    ∑ j, (B i j)^2 * (roots V i)⁻¹ = roots V i ^ 2 := by
  rw [← sum_mul,rows_diag V h i,← cube V i]
  by_cases hz : roots V i = 0
  · simp [hz]
  field_simp

theorem same_level (h : B*Bᵀ = diagonal V.d) (h' : Bᵀ*B = diagonal W.d) :
    level V = level W := by
  have e : diagonal V.d*B = B*diagonal W.d := by rw [← h,← h',Matrix.mul_assoc]
  calc
    level V = ∑ i, ∑ j, (B i j)^2 * (roots V i)⁻¹ :=
      sum_congr rfl fun i _ => (row_weight V h i).symm
    _ = ∑ i, ∑ j, (B i j)^2 * (roots W j)⁻¹ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h0 : B i j = 0
      · simp [h0]
      have he := congrArg (fun A : Matrix I J ℝ => A i j) e
      rw [diagonal_mul,mul_diagonal,mul_comm] at he
      have he' := mul_left_cancel₀ h0 he
      simp only [roots,he']
    _ = level W := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => row_weight W (B := Bᵀ) (by simpa using h') j

theorem rotate : V.Oᵀ*M*V.O = diagonal V.d := by
  conv => lhs; lhs; rhs; rw [V.eq,rebuild]
  simp only [← Matrix.mul_assoc,V.right,Matrix.one_mul]
  rw [Matrix.mul_assoc,V.right,Matrix.mul_one]

theorem gram_swap (h : B*Bᵀ = M) (h' : Bᵀ*B = N) : level V = level W := by
  apply same_level V W (B := V.Oᵀ*B*W.O)
  · simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W.O, W.left, Matrix.one_mul,← Matrix.mul_assoc B,
      h,← Matrix.mul_assoc,rotate V]
  · simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.O, V.left, Matrix.one_mul,← Matrix.mul_assoc Bᵀ,
      h',← Matrix.mul_assoc,rotate W]

end LogRank.RootSelect
