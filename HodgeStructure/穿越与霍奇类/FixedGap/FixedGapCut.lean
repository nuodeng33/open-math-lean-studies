import FixedGapPivot

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem blocks {A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K} (h : Aᵀ = -A) :
    A.toBlocks₁₁ᵀ = -A.toBlocks₁₁ ∧ A.toBlocks₂₂ᵀ = -A.toBlocks₂₂ ∧
      A.toBlocks₁₂ᵀ = -A.toBlocks₂₁ ∧ A.toBlocks₂₁ᵀ = -A.toBlocks₁₂ :=
  ⟨congrArg Matrix.toBlocks₁₁ h,congrArg Matrix.toBlocks₂₂ h,
    congrArg Matrix.toBlocks₂₁ h,congrArg Matrix.toBlocks₁₂ h⟩

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem smaller {A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K} (h : Aᵀ = -A)
    [Invertible A.toBlocks₁₁] :
    (A.toBlocks₂₂ - A.toBlocks₂₁ * ⅟A.toBlocks₁₁ * A.toBlocks₁₂)ᵀ =
      -(A.toBlocks₂₂ - A.toBlocks₂₁ * ⅟A.toBlocks₁₁ * A.toBlocks₁₂) := by
  obtain ⟨ha,hd,hb,hc⟩ := blocks h
  rw [transpose_sub,transpose_mul,transpose_mul,hd,hb,hc,inverse_skew ha]
  simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
  abel

end FixedGap
