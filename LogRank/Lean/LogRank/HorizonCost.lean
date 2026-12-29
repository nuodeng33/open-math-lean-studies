module

public import LogRank.HorizonCount

/-! Asymmetric rescaling keeps the total radius multiplier unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Grade Rounds
variable {b v : ℕ}
set_option exponentiation.threshold 70000

theorem scale (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) :
    2*(k:ℝ) ≤ (v:ℝ)^28 ∧ (2*(k:ℝ)/(v:ℝ)^28)^k ≤ target b := by
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := budget_v (budget_relax hv); omega)
  have h := pow_le_pow_right₀ h₁ (show 16 ≤ 28 by decide)
  obtain ⟨hL,ht⟩ := budget_scale hk (budget_relax hv) hb
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk (budget_relax hv) hb)
  refine ⟨hL.trans h,?_⟩
  have h₀ := zero_lt_one.trans_le h₁
  exact (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h) k).trans
      (ht.trans (relax h₂))

theorem tail (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hd : d+d+1 ≤ b) :
    ((d+d:ℕ):ℝ)+1 ≤ target b^2 * (((v:ℝ)^4)^(2*k+1))^2 := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk (budget_relax hv) hb)
  have hp := b_pos h₂
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := budget_v (budget_relax hv); omega)
  have hh : (b:ℝ)^8 ≤ ((v:ℝ)^4)^(2*k+1) := by
    rw [hb,Nat.cast_pow,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ b)
  apply (le_self_pow₀ (b_one h₂) (by decide : (4:ℕ) ≠ 0)).trans_eq
  rw [target]
  field_simp

theorem fee (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hd : d+d+1 ≤ b) :
    ((2:ℝ)*(↑(2*k:ℕ)+1))^(64*(2*k)) * ((d:ℝ)+1) * target b ≤
      (1/(b:ℝ)^2)^2 := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk (budget_relax hv) hb)
  have hp := b_pos h₂
  have hu : (d:ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (budget_inversion hv hb) hu
    (by positivity) hp.le) ((p_pos h₂).le.trans (relax h₂))).trans
  rw [target]
  field_simp
  exact le_rfl

end LogRank.Horizon
