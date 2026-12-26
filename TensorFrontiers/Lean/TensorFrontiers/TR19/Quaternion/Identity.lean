module

public import TensorFrontiers.TR19.Quaternion.Blocks
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Quaternionic witnesses

The four slices implement multiplication by a quaternion. Deleting the real
coordinate on both axes gives a three-dimensional block whose squared norm
defect is exactly the square of a dot product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Square

open Pencil
open scoped Matrix

private def quat : Family 4 4 :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0,-1, 0, 0; 1, 0, 0, 0; 0, 0, 0,-1; 0, 0, 1, 0],
    !![0, 0,-1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0,-1, 0, 0],
    !![0, 0, 0,-1; 0, 0,-1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]

private def imag : Family 4 3 :=
  fun i => (quat i).submatrix Fin.succ Fin.succ

private def scalar : Family 4 1 :=
  ![!![1],0,0,0]

private theorem quat_norm (v x : Fin 4 → ℝ) :
    vecSq (x ᵥ* combine quat v) = vecSq v * vecSq x := by
  simp [vecSq, Matrix.vecMul, dotProduct, combine, quat, Fin.sum_univ_succ]
  ring

private theorem imag_norm (v : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    vecSq (x ᵥ* combine imag v) + (v 1 * x 0 + v 2 * x 1 + v 3 * x 2) ^ 2 =
      vecSq v * vecSq x := by
  simp [vecSq, Matrix.vecMul, dotProduct, combine, imag, quat, Fin.sum_univ_succ]
  ring

theorem profile_four : Profile 4 4 4 0 := by
  refine ⟨quat, ?_, ?_⟩
  · intro v hv x
    rw [quat_norm, hv]
  · intro i
    fin_cases i <;> norm_num [matSq, vecSq, quat, Fin.sum_univ_succ]

theorem profile_three : Profile 4 3 2 1 := by
  refine ⟨imag, ?_, ?_⟩
  · intro v hv x
    have h := imag_norm v x
    rw [hv] at h
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h
  · intro i
    fin_cases i <;> norm_num [matSq, vecSq, imag, quat, Fin.sum_univ_succ]

theorem profile_one : Profile 4 1 0 1 := by
  refine ⟨scalar, ?_, ?_⟩
  · intro v hv x
    have hle : v 0 ^ 2 ≤ vecSq v :=
      Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    have h := mul_le_mul_of_nonneg_left (hle.trans_eq hv) (sq_nonneg (x 0))
    simpa [vecSq, Matrix.vecMul, dotProduct, combine, scalar, Fin.sum_univ_succ, mul_pow] using h
  · intro i
    fin_cases i <;> norm_num [matSq, vecSq, scalar, Fin.sum_univ_succ]

/-- A scalar or a three-dimensional compression starts the construction. -/
theorem profile_odd (p : ℕ) (hp : Odd p) : Profile 4 p ((p : ℝ) - 1) 1 := by
  have full : Profile 4 4 (4 : ℕ) 0 := by norm_num; exact profile_four
  have base1 : Profile 4 1 ((1 : ℕ) - (1 : ℝ)) 1 := by norm_num; exact profile_one
  have base3 : Profile 4 3 ((3 : ℕ) - (1 : ℝ)) 1 := by norm_num; exact profile_three
  obtain ⟨b,hb⟩ : ∃ b : ℕ, p = 1 + b * 4 ∨ p = 3 + b * 4 := by
    rw [Nat.odd_iff] at hp
    exact ⟨p / 4, by omega⟩
  rcases hb with rfl | rfl
  · exact base1.extend full b
  · exact base3.extend full b

end TensorFrontiers.TR19.Square
