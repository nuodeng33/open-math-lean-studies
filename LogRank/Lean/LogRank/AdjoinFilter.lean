module

public import LogRank.AdjoinPair

/-! Independent soft cutoffs with the sharp squared preimage price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Adjoin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {U : Matrix I J ℝ} {F : Matrix I I ℝ} {R μ η : ℝ}

theorem factor (hf : Shrink U (R^2)⁻¹ F) :
    F = U * Flint.pull U R F ∧ Cost (Flint.pull U R F) ((R/2)^2) ∧
      Angle.mass (Flint.pull U R F) ≤ (R^2)^2 * Angle.mass U := by
  have hj : Flint.Joint U (0 : Matrix I Unit ℝ) R F := by
    refine ⟨hf.pos,hf.symmetric,?_⟩
    intro v
    have he : fromCols U (0 : Matrix I Unit ℝ) * (fromCols U (0 : Matrix I Unit ℝ))ᵀ =
        U * Uᵀ := by
      ext i j
      simp [Matrix.mul_apply,Fintype.sum_sum_type]
    rw [mulVec_mulVec,he,← mulVec_mulVec]
    exact hf.normal v
  exact ⟨by simpa only [Matrix.zero_mul,add_zero] using hj.split, hj.first, hj.pull_mass U⟩

theorem posterior {h : ℕ} {V : Matrix (Key Z h) J ℝ} {P G : Op Z h}
    (hg : Shrink V (R^2)⁻¹ G) (hz : ∀ i, V (Jet.empty Z h) i = 0)
    (hm : Angle.mass V ≤ μ) (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    (∀ i, G (Jet.empty Z h) i = 0) ∧ Angle.mass G ≤ (R/2)^2 * μ ∧
      Cost (down Z h * G - P * (down Z h * G)) ((η * (R/2))^2) := by
  obtain ⟨he,hb,_⟩ := factor hg
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [he]
    simp [Matrix.mul_apply,hz]
  · rw [he]
    exact (hb.right_mul (sq_nonneg _) _).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  rw [he,← Matrix.mul_assoc (down Z h),← Matrix.mul_assoc P,← Matrix.sub_mul,mul_pow]
  exact hv.comp hb (sq_nonneg _)

end LogRank.Adjoin
