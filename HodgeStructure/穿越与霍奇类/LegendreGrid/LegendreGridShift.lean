import LegendreGridCoerce

namespace LegendreGrid

open Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def paid (F : Type*) [Field F] [Fintype F] [DecidableEq F] (q : ℤ) :=
  ∃ x, first F *ᵥ x = q • (second F).col 0

theorem twice (h : ringChar F ≠ 2) {q : ℤ} (hq : paid F q) :
    ∃ y, first F *ᵥ y = (2 * q) • (1 : Matrix F F ℤ).col 0 := by
  obtain ⟨x, hx⟩ := hq
  refine ⟨q • (-(allOnes F).col 0) - x, ?_⟩
  rw [mulVec_sub, mulVec_smul, mulVec_neg, ← col_mul_eq_mulVec_col, first_ones h, hx]
  ext i
  simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, Matrix.smul_apply,
    Matrix.neg_apply, Pi.neg_apply, second, Matrix.sub_apply, smul_eq_mul]
  ring

theorem shifted (h : ringChar F ≠ 2) {q : ℤ} (hq : paid F q) :
    ∃ y, first F *ᵥ y = (2 * q) • (1 : Matrix F F ℤ).col 1 := by
  obtain ⟨y, he⟩ := twice h hq
  refine ⟨rot F *ᵥ y, ?_⟩
  rw [mulVec_mulVec, first_shift, ← mulVec_mulVec, he, mulVec_smul,
    ← col_mul_eq_mulVec_col, Matrix.mul_one]
  congr 1
  ext i
  simp [rot, Matrix.one_apply]

theorem mate_col (h : ringChar F ≠ 2) (i j : F) :
    (first F *ᵥ (mate F).col j) i =
      (if i = j then 1 - χ (-1 : F) * ↑(Fintype.card F) else 0) -
      (if i = j + 1 then 4 else 0) + (if i = j + 1 + 1 then 4 else 0) := by
  rw [← col_mul_eq_mulVec_col, relation h, Matrix.col_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, rot_right]
  simp [rot, Matrix.one_apply]

end LegendreGrid
