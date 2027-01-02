module

public import LogRank.MicaPower
public import LogRank.ShrinkBounds

/-! The squared displacement of the fitted vector is retained in the regularized least squares inequality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

theorem optimum (hu : Shrink U t P) (x : I → ℝ) :
    en (Uᵀ *ᵥ (x - P *ᵥ x)) + t * en (P *ᵥ x) = t * (x ⬝ᵥ P *ᵥ x) := by
  have h := hu.basic x (x - P *ᵥ x)
  rw [sub_dotProduct] at h
  unfold en
  linarith only [h]

theorem lower (hu : Shrink U t P) (x y : I → ℝ) :
    t*(x ⬝ᵥ P *ᵥ x) + t * en (y - P *ᵥ x) ≤
      en (Uᵀ *ᵥ (x-y)) + t * en y := by
  have h := hu.basic x (y - P *ᵥ x)
  have hi : x-y = (x-P *ᵥ x) - (y-P *ᵥ x) := by abel
  rw [hi,Matrix.mulVec_sub,en_sub (Uᵀ *ᵥ _),dotProduct_comm (Uᵀ *ᵥ _),h,
    en_sub,sub_dotProduct,← optimum hu]
  have he := en_nn (Uᵀ *ᵥ (y - P *ᵥ x))
  unfold en at *
  linarith only [he]

theorem psd_of (hs : Aᵀ = A) (hh : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v) : A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨by rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,hs],
    fun v => by rw [star_trivial]; exact hh v⟩

theorem shrink_pos (hu : Shrink U t P) : P.PosSemidef := by
  apply psd_of hu.symmetric
  intro x
  apply nonneg_of_mul_nonneg_right _ hu.pos
  rw [← optimum hu]
  exact add_nonneg (en_nn _) (mul_nonneg hu.pos.le (en_nn _))

theorem shrink_neg (hu : Shrink U t P) : (1-P).PosSemidef := by
  apply psd_of (by rw [transpose_sub,transpose_one,hu.symmetric])
  intro x
  have ht := en_nn (x-P *ᵥ x)
  rw [en_sub] at ht
  have hb := hu.positive x
  rw [sub_dotProduct] at hb
  rw [sub_mulVec,one_mulVec,dotProduct_sub]
  unfold en at ht
  linarith only [hb,ht]

end LogRank.Mica
