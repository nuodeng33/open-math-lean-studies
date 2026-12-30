import Mathlib.LinearAlgebra.Matrix.Rank

/-! For a finite family of columns over an ordered field the Gram
operator has their full image, also after an invertible pairing on the
right. No independence of the columns or sign of the pairing is needed. -/

namespace Punctual

open scoped Matrix

variable {F I L : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype I] [Fintype L]

theorem gram_range (M : Matrix I L F) :
    LinearMap.range (M * Mᵀ).mulVecLin = LinearMap.range M.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
      Matrix.rank_self_mul_transpose]

theorem twisted_gram_range (M : Matrix I L F) {J : Matrix I I F}
    (hJ : Function.Surjective J.mulVecLin) :
    LinearMap.range (M * Mᵀ * J).mulVecLin = LinearMap.range M.mulVecLin := by
  rw [Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hJ),
    gram_range]

theorem transvection_range {M : Matrix I L F} {J : Matrix I I F}
    {T : Module.End F (I → F)} {c : F}
    (hJ : Function.Surjective J.mulVecLin) (hc : c ≠ 0)
    (hT : T - 1 = c • (M * Mᵀ * J).mulVecLin) :
    LinearMap.range (T - 1) = LinearMap.range M.mulVecLin := by
  rw [hT, LinearMap.range_smul _ _ hc, twisted_gram_range M hJ]

end Punctual
