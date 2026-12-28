module

public import LogRank.MixingCriterion

/-! Least-squares shrinkage on both sides of a rectangular map.
All estimates hold without invertibility of the unshifted covariance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


def en (v : I → ℝ) := v ⬝ᵥ v

theorem en_nn (v : I → ℝ) : 0 ≤ en v := nn _

theorem en_sum (v : I → ℝ) : en v = ∑ i, (v i)^2 := by simp only [en,dotProduct,sq]

theorem en_sub (v w : I → ℝ) :
    en (v-w) = en v + en w - 2*(v ⬝ᵥ w) := by
  simp only [en,sub_dotProduct,dotProduct_sub,dotProduct_comm w v]
  ring

theorem en_add (v w : I → ℝ) : en (v+w) ≤ 2*(en v + en w) := by
  have h := en_nn (v-w)
  rw [en_sub] at h
  simp only [en,add_dotProduct,dotProduct_add,dotProduct_comm w v] at h ⊢
  linarith

theorem en_tri (u v w : I → ℝ) : en (u-w) ≤ 2*(en (u-v) + en (v-w)) := by
  simpa only [sub_add_sub_cancel] using en_add (u-v) (v-w)

theorem adjoint (M : Matrix I J ℝ) (v : I → ℝ) (w : J → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec,mulVec_transpose]

structure Shrink (M : Matrix I J ℝ) (t : ℝ) (P : Matrix I I ℝ) : Prop where
  pos : 0 < t
  symmetric : Pᵀ = P
  normal : ∀ v, M *ᵥ (Mᵀ *ᵥ (v - P *ᵥ v)) = t • (P *ᵥ v)

theorem shrink_exists (M : Matrix I J ℝ) (ht : 0 < t) : ∃ P, Shrink M t P := by
  classical
  let W : Matrix I I ℝ := t • (1 : Matrix I I ℝ) + M*Mᵀ
  have h : W.PosDef := (PosDef.one.smul ht).add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose M)
  let P := (1 : Matrix I I ℝ) - t • W⁻¹
  refine ⟨P,ht,?_,?_⟩
  · unfold P
    rw [transpose_sub,transpose_one,transpose_smul,sym h.inv.posSemidef]
  intro v
  have hw : W * P = M*Mᵀ := by
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
      Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp h.isUnit)]
    unfold W
    abel
  have hv := congrArg (fun B => B *ᵥ v) hw
  change (W * P) *ᵥ v = (M*Mᵀ) *ᵥ v at hv
  rw [← mulVec_mulVec,show W = t • (1 : Matrix I I ℝ) + M*Mᵀ from rfl,add_mulVec,smul_mulVec,one_mulVec] at hv
  rw [mulVec_mulVec,Matrix.mulVec_sub,← hv,add_sub_cancel_right]

end LogRank.Compression
