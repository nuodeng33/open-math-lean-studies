module

public import LogRank.FrostContradiction

/-! Doubling the operator norm costs a factor two per residual position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens

open Finset Matrix Match Moment

variable {H L : Type} [Fintype H] [Fintype L] {v : H → ℝ} {w : L → ℝ}
    {B E : Matrix H L ℝ}

theorem half_contract (hw : w ⬝ᵥ w = 1) (h : B *ᵥ w = v)
    (hb : opLE B 2) :
    Contract (((2:ℝ)⁻¹ • (B - vecMulVec v w))ᵀ) := by
  have hs := (hb.normalize (by norm_num)).trans
  intro x
  have h₀ := hs x
  rw [transpose_smul, test_scale] at h₀
  have h1 : (B - vecMulVec v w)ᵀ *ᵥ x = Bᵀ *ᵥ x - (v ⬝ᵥ x) • w := by
    rw [transpose_sub, transpose_vecMulVec, sub_mulVec]
    congr 1
    funext i
    simp only [mulVec, vecMulVec_apply, dotProduct, mul_assoc, ← mul_sum,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hh : w ⬝ᵥ Bᵀ *ᵥ x = v ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, h]
  change test _ _ ≤ _
  rw [transpose_smul, test_scale, test, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hw, hh,
    dotProduct_comm (Bᵀ *ᵥ x) w, hh]
  simp only [smul_eq_mul]
  unfold test at h₀
  nlinarith [ sq_nonneg (v ⬝ᵥ x)]

private theorem copies_half (E : Matrix H L ℝ) (g : ℕ) :
    mass (sym (copies E g)) =
    ((2:ℝ)^g)^2 * mass (sym (copies ((2:ℝ)⁻¹ • E) g)) := by
  have he : sym (copies E g) = (2:ℝ)^g • sym (copies ((2:ℝ)⁻¹ • E) g) := by
    have he' : copies E g = fun z => (2:ℝ)^g * copies ((2:ℝ)⁻¹ • E) g z := by
      funext z
      simp only [copies, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow]
      norm_num
    rw [he']
    funext z
    simp only [sym, shuffle, av_smul, Pi.smul_apply, smul_eq_mul]
  rw [he, mass, mass, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

theorem copies_bound (hE : Contract (((2:ℝ)⁻¹ • E)ᵀ)) {S : ℝ} (hS : mMass E ≤ S) (g : ℕ) :
    mass (sym (copies E g)) ≤ ((2:ℝ)^g)^2 * (2^g * Real.exp S) := by
  have hs : mMass ((2:ℝ)⁻¹ • E) ≤ S := by
    refine le_trans ?_ hS
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    simp only [Matrix.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (E i j)]
  rw [copies_half]
  exact mul_le_mul_of_nonneg_left (sym_copies_mass_le hE hs g) (sq_nonneg _)

end LogRank.Lens
