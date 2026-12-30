module

public import LogRank.BrookSplitLetter
public import LogRank.BrookOrder
public import LogRank.BrookLaw

/-! The two half families obey the central formal group law in the coefficient algebra. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {Z : Type} [Fintype Z] {d k : ℕ}

theorem law_changeProduct {U : Op Z d} (h : U * Uᵀ = 1) : Law (changeProduct U) :=
  Law.of_real (changeProduct_comm U) (changeProduct_assoc h)

theorem letterWord_deep (U : Op Z d) : Deep (positive₁ Z d) 1 (letterWord U) := by
  intro i
  rw [pow_one]
  exact letterWord_positive U i

theorem left_letterWord_deep (U : Op Z (k+k)) :
    Deep (positive₂ Z k) 1 (left Z k ∘ letterWord U) := by
  intro i
  rw [pow_one,Function.comp_apply,left_mem_positive₂]
  exact letterWord_positive U i

theorem right_letterWord_deep (U : Op Z (k+k)) :
    Deep (positive₂ Z k) 1 (right Z k ∘ letterWord U) := by
  intro i
  rw [pow_one,Function.comp_apply,right_mem_positive₂]
  exact letterWord_positive U i

theorem split_letterWord_deep (U : Op Z (k+k)) :
    Deep (positive₂ Z k) 1 (split Z k ∘ letterWord U) := by
  intro i
  rw [pow_one,Function.comp_apply,split_mem_positive₂]
  exact letterWord_positive U i

theorem split_letterWord_fuse {U : Op Z (k+k)} (h : U * Uᵀ = 1) :
    split Z k ∘ letterWord U =
      (left Z k ∘ letterWord U) + (right Z k ∘ letterWord U) +
      fuse (changeProduct U) (left Z k ∘ letterWord U) (right Z k ∘ letterWord U) := by
  funext i
  rw [Function.comp_apply,split_letterWord h,Fintype.sum_prod_type]
  rfl

end LogRank.Square.Fast.Brook
