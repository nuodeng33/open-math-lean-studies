module

public import LogRank.LensResidual

/-! Absorb the residual scaling in the existing binomial denominator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens

open Finset Matrix Match
variable {g b p : ℕ} {I : Finset (Fin g)}

private theorem scaled_weight (hb : 1 ≤ b)
    (hg : (2*b+1)*I.card ≤ g) {a : PairSet g} (ha : a ∈ omitted I p) :
    ((g.choose (support I a).card : ℝ)⁻¹ * 2^(support I a).card) ^ 2 * 2^(support I a).card ≤
      ((b:ℝ)^(I.card - p))⁻¹ ^ 2 * 2^I.card := by
  obtain ⟨h₁,h₂⟩ := support_card ha
  have hb₀ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb₁ : 0 < (b:ℝ) := zero_lt_one.trans_le hb₀
  have h₃ := choose_power ((Nat.mul_le_mul_left _ h₂).trans hg)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow] at h₃
  have h₄ : (0:ℝ) < g.choose (support I a).card := lt_of_lt_of_le (by positivity) h₃
  have hi : (g.choose (support I a).card : ℝ)⁻¹ * 2^(support I a).card ≤
      ((b:ℝ)^(I.card - p))⁻¹ := by
    rw [inv_mul_le_iff₀ h₄, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb₀ h₁) (by positivity)).trans h₃
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi _)
    (pow_le_pow_right₀ (by norm_num) h₂) (by positivity) (by positivity)

variable {H L : Type} [Fintype H] [Fintype L] {v : H → ℝ} {w : L → ℝ}
    {B E : Matrix H L ℝ} {S : ℝ}

theorem remainder_mass_le (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : B = E + vecMulVec v w) (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0)
    (hE : Contract (((2:ℝ)⁻¹ • E)ᵀ)) (hS : mMass E ≤ S)
    (hb : 1 ≤ b) (hg : (2*b+1)*I.card ≤ g) (p : ℕ) :
    mass (remainder v w B E I p) ≤
      (18:ℝ)^I.card * ((b:ℝ)^(I.card-p))⁻¹ ^ 2 * Real.exp S := by
  let r := ((b:ℝ)^(I.card-p))⁻¹ ^ 2 * 2^I.card * Real.exp S
  have ht (a) (ha : a ∈ omitted I p) :
      mass (summand v w E I a) ≤ r := by
    rw [mass_summand, mass_sym_residual hv hw he hf]
    refine (mul_le_mul_of_nonneg_left (copies_bound hE hS _) (sq_nonneg _)).trans ?_
    unfold r
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (scaled_weight hb hg ha) (Real.exp_nonneg _)
  rw [funext (remainder_expansion h I p)]
  refine (mass_sum_le (omitted I p) (summand v w E I) ht).trans ?_
  calc
    _ ≤ ((3:ℝ)^I.card)^2 * r := by
      apply mul_le_mul_of_nonneg_right _ (by unfold r; positivity)
      have hc : ((omitted I p).card : ℝ) ≤ (3:ℝ)^I.card := by
        exact_mod_cast omitted_card_le I p
      gcongr
    _ = _ := by
      unfold r
      rw [show (18:ℝ) = 3^2 * 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
      ring

end LogRank.Lens
