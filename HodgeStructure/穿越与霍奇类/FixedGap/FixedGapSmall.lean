import FixedGapCut

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem drop_pair {A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K} (h : Aᵀ = -A)
    (hn : A.toBlocks₁₁ 0 1 ≠ 0) :
    ∃ C : Matrix ι ι K, Cᵀ = -C ∧ A.det = A.toBlocks₁₁ 0 1 ^ 2 * C.det := by
  have ha := (blocks h).1
  let _ : Invertible A.toBlocks₁₁ := invertibleOfIsUnitDet _ (by
    rw [small_det ha]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hn))
  refine ⟨_,smaller h,?_⟩
  have eq := det_fromBlocks₁₁ A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
  rwa [fromBlocks_toBlocks,small_det ha] at eq

end FixedGap
