import LegendreGridCorrelation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing

namespace LegendreGrid

open Matrix

def allOnes (F : Type*) : Matrix F F ℤ := of fun _ _ => 1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def grid (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix F F ℤ := of fun i j => χ (i-j)

def rot (F : Type*) [Field F] [DecidableEq F] : Matrix F F ℤ :=
  of fun i j => if i = j + 1 then 1 else 0

noncomputable def first (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  grid F + 1 - (2 : ℤ) • rot F

def second (F : Type*) [DecidableEq F] := allOnes F - (2 : ℤ) • (1 : Matrix F F ℤ)

theorem first_sign (i j : F) : first F i j = 1 ∨ first F i j = -1 := by
  simp only [first, grid, rot, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, of_apply, smul_eq_mul]
  by_cases h : i = j
  · subst i
    left
    have h1 : j ≠ j + 1 := by simp
    simp [h1, chi_zero]
  rw [ite_eq_right h]
  by_cases h1 : i = j + 1
  · subst i; right; simp [chi_one]
  simpa [h1] using (sign_of (sub_ne_zero.mpr h))

omit [Field F] [Fintype F] in
theorem second_sign (i j : F) : second F i j = 1 ∨ second F i j = -1 := by
  simp only [second, allOnes, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, of_apply, smul_eq_mul]
  split <;> omega

theorem gram (h : ringChar F ≠ 2) :
    (grid F)ᵀ * grid F = (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - allOnes F := by
  ext i j
  simp only [grid, allOnes, Matrix.mul_apply, transpose_apply, of_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [two_sums h]
  split <;> simp

end LegendreGrid
