module

public import LogRank.RootPriceOld

/-! Estimate the next spectral sum even when a coordinate has zero energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] {a d : I → ℝ} {M : Matrix I I ℝ}

def roots (W : StatePick.View M) (i : I) := W.d i ^ ((3 : ℕ) : ℝ)⁻¹

theorem roots_nn (W : StatePick.View M) (i : I) : 0 ≤ roots W i :=
  Real.rpow_nonneg (W.nn _) _

theorem cube (W : StatePick.View M) (i : I) : roots W i ^ 3 = W.d i :=
  Real.rpow_inv_natCast_pow (W.nn i) (by decide : (3:ℕ) ≠ 0)

theorem tangent {w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) :
    3*w*u^2 ≤ 2*u^3 + w^3 := by
  linarith only [mul_nonneg (sq_nonneg (u-w)) (add_nonneg (mul_nonneg
    (show (0:ℝ) ≤ 2 by norm_num) hu) hw)]

theorem row_sq (W : StatePick.View M) (i : I) : (∑ j, (W.O i j)^2) = 1 := by
  simpa [Matrix.mul_apply,pow_two] using congrArg (fun N : Matrix I I ℝ => N i i) W.left

theorem col_sq (W : StatePick.View M) (j : I) : (∑ i, (W.O i j)^2) = 1 := by
  simpa [Matrix.mul_apply,pow_two] using congrArg (fun N : Matrix I I ℝ => N j j) W.right

theorem diagonal_eq (W : StatePick.View M) (i : I) :
    (∑ j, (W.O i j)^2 * (roots W j)^3) = M i i := by
  conv => rhs; rw [W.eq,BinaryGrowth.rebuild,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply,cube]
  ring

theorem flat_zero (W : StatePick.View M) {i : I} (hz : M i i = 0) :
    (∑ j, (W.O i j)^2 * (roots W j)^2) = 0 := by
  have hn (j : I) := roots_nn W j
  have h := (diagonal_eq W i).trans hz
  apply sum_eq_zero
  intro j _
  have hk : (W.O i j)^2 * (roots W j)^3 ≤ 0 :=
    (single_le_sum (s := univ) (f := fun j => (W.O i j)^2 * (roots W j)^3)
      (fun j _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hn j) _)) (mem_univ j)).trans_eq h
  rcases mul_eq_zero.mp (le_antisymm hk (mul_nonneg (sq_nonneg _)
    (pow_nonneg (hn j) _))) with e|e
  · rw [e,zero_mul]
  · simp [eq_zero_of_pow_eq_zero e]

end LogRank.RootPrice
