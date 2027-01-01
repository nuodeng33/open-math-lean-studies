import LegendreGridLower

namespace LegendreGrid

open Matrix

variable {F : Type*} [Fintype F] [DecidableEq F]

theorem all_det :
    (1 + allOnes F).det = 1 + (Fintype.card F : ℤ) := by
  let u : F → ℤ := fun _ => 1
  have he : allOnes F = replicateCol Unit u * replicateRow Unit u := by
    ext i j
    simp [allOnes, Matrix.mul_apply, u]
  rw [he, det_one_add_replicateCol_mul_replicateRow]
  simp [u, dotProduct]

variable [Field F]

theorem dense (h : ringChar F ≠ 2) :
    (grid F - allOnes F)ᵀ * (grid F - allOnes F) =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) +
      ((Fintype.card F : ℤ) - 1) • allOnes F := by
  rw [transpose_sub, ones_t, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    gram h, zero_right h, zero_left h, ones_sq, sub_smul, one_smul]
  abel

theorem split_det (h : ringChar F ≠ 2) :
    let D := grid F - allOnes F
    let Y := 1 - (rot F + rot F)
    (D + Y).det = (first F).det * (1 + (Fintype.card F : ℤ)) := by
  dsimp only
  rw [← all_det, ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, first_ones h]
  congr 1
  unfold first
  rw [two_smul]
  abel

theorem lower_matrix (h : ringChar F ≠ 2) :
    ∃ A B C : Matrix F F ℤ, A.det = (first F).det * (1 + (Fintype.card F : ℤ)) ∧
    (2 : ℤ) • (Aᵀ * A) = Bᵀ * B + (4 : ℤ) • (Cᵀ * C) +
      ((Fintype.card F : ℤ) - 1) • allOnes F + ((Fintype.card F : ℤ) - 18) • (1 : Matrix F F ℤ) :=
  ⟨_, _, _, split_det h, completed ortho (dense h)⟩

end LegendreGrid
