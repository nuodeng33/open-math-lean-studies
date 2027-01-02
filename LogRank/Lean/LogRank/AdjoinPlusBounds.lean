module

public import LogRank.AdjoinPlusOrder

/-! The first cutoff keeps its sharp preimage price. The second spends one power of its radius. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I J L : Type} [Fintype Z] [Fintype I] [Fintype J] [Fintype L]
    {R μ η : ℝ} {h : ℕ}

theorem original {U : Matrix I J ℝ} {F : Matrix I I ℝ} {A : Matrix I L ℝ}
    (hf : Shrink U (R^2)⁻¹ F) (ha : (F*Fᵀ-A*Aᵀ).PosSemidef) :
    Contractive A ∧ ∃ B : Matrix J L ℝ, A = U*B ∧ Cost B ((R/2)^2) ∧
      Angle.mass B ≤ (R^2)^2 * Angle.mass U := by
  obtain ⟨C,hc,he⟩ := douglas ha
  obtain ⟨hu,hb,hm⟩ := Adjoin.factor hf
  refine ⟨he.symm ▸ product_short hf.short hc,Flint.pull U R F*C,?_,?_,
    (adv_mass_right hc _).trans hm⟩
  · exact he.trans (by rw [← Matrix.mul_assoc,← hu])
  simpa only [mul_one] using hb.comp (cost_one hc) (sq_nonneg _)

theorem posterior {V : Matrix (Key Z h) J ℝ} {P G : Op Z h} {H : Matrix (Key Z h) L ℝ}
    (hg : Shrink V (R^2)⁻¹ G) (hh : (G-H*Hᵀ).PosSemidef)
    (hz : ∀ i, V (Jet.empty Z h) i = 0) (hm : Angle.mass V ≤ μ)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    Contractive H ∧ (∀ i, H (Jet.empty Z h) i = 0) ∧ Angle.mass H ≤ R^2 * μ ∧
      Cost (down Z h * H - P * (down Z h * H)) ((R*η)^2) := by
  obtain ⟨hH,C,hc,he⟩ := dominated hg hh
  refine ⟨hH,?_,?_,?_⟩
  · intro i
    rw [he]
    simp [Matrix.mul_apply,hz]
  · rw [he]
    refine (adv_mass_right hc _).trans ?_
    rw [adv_mass_smul]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have hs : Cost (R • (down Z h * V - P * (down Z h * V))) ((R*η)^2) := by
    intro v
    rw [smul_mulVec,en_factor,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv v) (sq_nonneg _)
  rw [he,← Matrix.mul_assoc (down Z h),← Matrix.mul_assoc P,← Matrix.sub_mul,
    Matrix.mul_smul,Matrix.mul_smul,← smul_sub]
  simpa only [mul_one] using hs.comp (cost_one hc) (sq_nonneg _)

end LogRank.AdjoinPlus
