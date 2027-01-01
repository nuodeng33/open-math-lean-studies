import LegendreGridCircuits

namespace LegendreGrid

open Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem grid_sq (h : ringChar F ≠ 2) : grid F * grid F =
    χ (-1 : F) • ((Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - allOnes F) := by
  rw [← gram h, grid_t, Matrix.smul_mul, smul_smul, norm_of (neg_ne_zero.mpr one_ne_zero),
    one_smul]

omit [Field F] [DecidableEq F] in
theorem ones_sq : allOnes F * allOnes F = (Fintype.card F : ℤ) • allOnes F := by
  ext i j
  simp [Matrix.mul_apply, allOnes]

theorem rot_ones : rot F * allOnes F = allOnes F := by
  ext i j
  rw [rot_left]
  rfl

theorem first_ones (h : ringChar F ≠ 2) : first F * allOnes F = -allOnes F := by
  unfold first
  rw [Matrix.sub_mul, Matrix.add_mul, zero_sum h, Matrix.one_mul,
    Matrix.smul_mul, rot_ones, zero_add, two_smul]
  rw [sub_add_cancel_left]

theorem first_shift : first F * rot F = rot F * first F := by
  unfold first
  rw [Matrix.sub_mul, Matrix.add_mul, commute, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]

theorem difference_sq {R : Type*} [Ring R] {a s : R} (h : a * s = s * a) :
    (a + 1 - (s + s)) * (1 - (s + s) - a) =
      1 - a * a - (4 : ℕ) • s + (4 : ℕ) • (s * s) := by
  have hh : a * (1 - (s+s)) = (1 - (s+s)) * a := by
    rw [mul_sub, sub_mul, mul_add, add_mul, h, mul_one, one_mul]
  rw [show a + 1 - (s+s) = a + (1 - (s+s)) by noncomm_ring]
  rw [mul_sub, add_mul, add_mul, hh]
  noncomm_ring

noncomputable def mate (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  1 - (rot F + rot F) - grid F + χ (-1 : F) • allOnes F

theorem relation (h : ringChar F ≠ 2) :
    first F * mate F =
      ((1 : ℤ) - χ (-1 : F) * Fintype.card F) • (1 : Matrix F F ℤ)
        - (4 : ℕ) • rot F + (4 : ℕ) • (rot F * rot F) := by
  unfold mate
  rw [Matrix.mul_add, Matrix.mul_smul, first_ones h, first, two_smul, difference_sq commute,
    grid_sq h, sub_smul, one_smul, mul_smul, smul_sub, smul_neg]
  abel

end LegendreGrid
