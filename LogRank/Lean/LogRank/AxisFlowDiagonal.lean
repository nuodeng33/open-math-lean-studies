module

public import LogRank.AxisFlowBase

/-! Every solution of the shrinkage normal equations has the same diagonal in this frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem axes_left (V : Matrix I J ℝ) : axes V * (axes V)ᵀ = 1 :=
  (Arc.Sharp.axis V).left

theorem axes_right (V : Matrix I J ℝ) : (axes V)ᵀ * axes V = 1 :=
  (Arc.Sharp.axis V).right

theorem axes_gram (V : Matrix I J ℝ) :
    (axes V)ᵀ * (V * Vᵀ) = diagonal (Arc.Sharp.axis V).d * (axes V)ᵀ := by
  conv => lhs; rhs; rw [(Arc.Sharp.axis V).eq,BinaryGrowth.rebuild]
  change (axes V)ᵀ * (axes V * _ * (axes V)ᵀ) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,axes_right,Matrix.one_mul]

private theorem entry_unique {g y p q : ℝ} (hg : 0 ≤ g) (hp : 0 < (p^2)⁻¹)
    (he : g * (y-q) = (p^2)⁻¹ * q) :
    q = p^2 * g / (1 + p^2 * g) * y := by
  have hq : 0 < p^2 := inv_pos.mp hp
  have h := congrArg (p^2 * ·) he
  rw [← mul_assoc (p^2) ((p^2)⁻¹),mul_inv_cancel₀ hq.ne',one_mul] at h
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity : 1 + p^2 * g ≠ 0)]
  linarith only [h]

theorem shrink_frame (hf : Shrink V (ridge a κ t) F) (y : I → ℝ) :
    (axes V)ᵀ *ᵥ F *ᵥ y =
      diagonal (j V a κ t) *ᵥ (axes V)ᵀ *ᵥ y := by
  have h := congrArg ((axes V)ᵀ *ᵥ ·) (hf.normal y)
  change (axes V)ᵀ *ᵥ (V *ᵥ Vᵀ *ᵥ (y-F *ᵥ y)) =
    (axes V)ᵀ *ᵥ (ridge a κ t • (F *ᵥ y)) at h
  rw [mulVec_mulVec (y-F *ᵥ y),mulVec_mulVec,axes_gram,← mulVec_mulVec,
    Matrix.mulVec_sub,Matrix.mulVec_smul] at h
  ext k
  rw [mulVec_diagonal,j,x_sq]
  have h' := congrFun h k
  rw [mulVec_diagonal, Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h'
  exact entry_unique (Arc.Sharp.axis V |>.nn k) hf.pos h'

theorem shrink_diag (hf : Shrink V (ridge a κ t) F) :
    F = axes V * diagonal (j V a κ t) * (axes V)ᵀ := by
  apply mulVec_injective
  funext y
  rw [← mulVec_mulVec,← mulVec_mulVec,← shrink_frame hf,
    mulVec_mulVec,axes_left,one_mulVec]

end LogRank.AxisFlow
