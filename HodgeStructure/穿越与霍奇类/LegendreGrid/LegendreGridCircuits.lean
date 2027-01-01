import LegendreGridSigns

namespace LegendreGrid

open Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem grid_t : (grid F)ᵀ = χ (-1 : F) • grid F := by
  ext i j
  simp only [grid, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← chi_shift, neg_sub]

theorem zero_sum (h : ringChar F ≠ 2) : grid F * allOnes F = 0 := by
  ext i j
  simp only [grid, allOnes, Matrix.mul_apply, of_apply, mul_one, Matrix.zero_apply]
  exact ((Equiv.subLeft i).sum_comp χ).trans (chi_sum h)

theorem zero_right (h : ringChar F ≠ 2) : (grid F)ᵀ * allOnes F = 0 := by
  rw [grid_t, Matrix.smul_mul, zero_sum h, smul_zero]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem ones_t : (allOnes F)ᵀ = allOnes F := rfl

theorem zero_left (h : ringChar F ≠ 2) : allOnes F * grid F = 0 := by
  simpa only [transpose_mul, transpose_transpose, ones_t, transpose_zero]
    using congrArg Matrix.transpose (zero_right h)

theorem rot_right (x : Matrix F F ℤ) (i j : F) : (x * rot F) i j = x i (j+1) := by
  simp [rot, Matrix.mul_apply]

theorem rot_left (x : Matrix F F ℤ) (i j : F) : (rot F * x) i j = x (i-1) j := by
  simp only [rot, Matrix.mul_apply, of_apply, ← sub_eq_iff_eq_add]
  simp

theorem ortho : (rot F)ᵀ * rot F = 1 := by
  ext i j
  rw [rot_right]
  simp [rot, Matrix.one_apply, eq_comm]

theorem commute : grid F * rot F = rot F * grid F := by
  ext i j
  rw [rot_right, rot_left]
  simp only [grid, of_apply]
  congr 1
  ring

end LegendreGrid
