module

public import LogRank.CanopyBase
public import LogRank.CanopySplitSpectrum
public import LogRank.FacetFlowExclude

/-! The partial Gram trace bounds the mass of each fixed probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopySplit

open Finset Matrix Real Angle Moment
open scoped Classical

open Jet Compression Module

variable {L H Z : Type} [Fintype L] [Fintype H] [Fintype Z]
  {Q : Matrix Z (H × L) ℝ} {x : H → ℝ}

theorem section_mass (Q : Matrix Z (H × L) ℝ) (v : L → ℝ) :
    mass (sectionAt Q v) = test (rightShape Q)ᵀ v := by
  rw [← mass_trans,mass_sum]
  simp only [test,dotProduct,Fintype.sum_prod_type,mulVec,transpose_apply,
    rightShape,of_apply,sectionAt,sq]

theorem frame_mem {W : Functions L} (F : Frame W) (v : Fin (finrank ℝ W) → ℝ) :
    F.B *ᵥ v ∈ W := by
  have he : W = LinearMap.range F.B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      obtain ⟨w,rfl⟩ := F.image.ge hx
      exact ⟨F.Bᵀ *ᵥ w,by rw [mulVecLin_apply,mulVec_mulVec]; rfl⟩
    rw [Matrix.finrank_range_mulVecLin]
    simpa only [Fintype.card_fin] using F.B.rank_le_card_width
  exact he.ge ⟨v,rfl⟩

theorem right_le {a : ℝ}
    (hu : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → test Q (tens x w) ≤ a) (v : L → ℝ) :
    test Q (tens x v) ≤ a * (v ⬝ᵥ v) := by
  rcases (Angle.nn v).eq_or_lt with h|h
  · rw [dotProduct_self_eq_zero.mp h.symm,PrismLift.right_zero,dotProduct_zero,mul_zero]
  let b := (√(v ⬝ᵥ v))⁻¹
  have he : b^2 * (v ⬝ᵥ v) = 1 := by
    rw [show b = _ from rfl,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  have hn : (b • v) ⬝ᵥ (b • v) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,he]
  have hn' := hu _ hn
  rw [PrismLift.right_scale] at hn'
  apply le_of_mul_le_mul_left _ (show 0 < b^2 by unfold b; positivity)
  rw [mul_left_comm,he,mul_one]
  exact hn'

theorem test_add (Q : Matrix Z (H × L) ℝ) (x : H → ℝ) (v w : L → ℝ) :
    test Q (tens x (v+w)) ≤ 2 * (test Q (tens x v) + test Q (tens x w)) := by
  have he : tens x (v+w) = tens x v + tens x w := by
    funext i
    simp only [tens,Pi.add_apply,mul_add]
  rw [he,test,mulVec_add]
  exact en_add _ _

end LogRank.CanopySplit
