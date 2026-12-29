module

public import LogRank.GradeBudgetSize

/-! Scaling, tail, short measurements and inversion under the polynomial
lower bound on the auxiliary parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Rounds
variable {k b v d : ℕ}
set_option exponentiation.threshold 70000

theorem budget_scale (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v) (hb : b = v^k) :
    2*(k:ℝ) ≤ (v:ℝ)^16 ∧ (2*(k:ℝ)/(v:ℝ)^16)^k ≤ precision b := by
  have h : 2*(k:ℝ) ≤ v := by exact_mod_cast budget_horizon hv
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := budget_horizon hv; omega)
  have h₀ := zero_lt_one.trans_le h₁
  refine ⟨h.trans (le_self_pow₀ h₁ (by decide)),?_⟩
  have ht : 2*(k:ℝ)/(v:ℝ)^16 ≤ 1/(v:ℝ)^8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ h₁
      (by decide : (8:ℕ) ≠ 0))) (by positivity : 0 ≤ (v:ℝ)^8)).trans
    rw [← pow_add]
  apply (pow_le_pow_left₀ (by positivity) ht k).trans
  rw [precision,hb,Nat.cast_pow,div_pow,one_pow,← pow_mul,← pow_mul,Nat.mul_comm 8]

theorem budget_tail (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v) (hb : b = v^k)
    (hd : d+d+1 ≤ b) :
    ((d+d:ℕ):ℝ)+1 ≤ precision b^2 * (((v:ℝ)^16)^(2*k+1))^2 := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
  have hp := b_pos h₂
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := budget_v hv; omega)
  have hh : (b:ℝ)^16 ≤ ((v:ℝ)^16)^(2*k+1) := by
    rw [hb,Nat.cast_pow,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ b)
  apply (le_self_pow₀ (b_one h₂) (by decide : (16:ℕ) ≠ 0)).trans_eq
  rw [precision]
  field_simp

/-- Keep the exact cost of the recovery step. Three powers of the budget
are available here because the length only consumes one power. -/
theorem inverse_cube (hv : (2*k+2)^64 ≤ v) (hb : b = v^k) :
    ((2:ℝ)*(↑(2*k:ℕ)+1))^(64*(2*k)) ≤ (b:ℝ)^3 := by
  have hh : (2*(2*k+1))^2 ≤ (2*k+2)^3 := by
    by_cases hz : k = 0
    · subst k
      decide
    have ha : 2*(2*k+1) ≤ 2*(2*k+2) := by omega
    apply (Nat.pow_le_pow_left ha 2).trans
    rw [mul_pow,pow_succ' _ 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm := Nat.pow_le_pow_left hh (64*k)
  rw [← pow_mul,← pow_mul,show 2*(64*k)=64*(2*k) by ring,
    show 3*(64*k)=64*(k*3) by ring,pow_mul (2*k+2) 64] at hm
  rw [hb,Nat.cast_pow,← pow_mul]
  exact_mod_cast hm.trans (Nat.pow_le_pow_left hv _)

theorem budget_inversion (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) :
    ((2:ℝ)*(↑(2*k:ℕ)+1))^(64*(2*k)) ≤ b := by
  have hh : 2*(2*k+1) ≤ (2*k+2)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have he := Nat.pow_le_pow_left hh (64*(2*k))
  rw [← pow_mul] at he
  rw [hb,Nat.cast_pow]
  exact_mod_cast he.trans ((Nat.pow_le_pow_right (by omega) (show 2*(64*(2*k)) ≤ 65536*k by omega)).trans
    (by rw [pow_mul];exact Nat.pow_le_pow_left hv _))

theorem budget_price (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v) (hb : b = v^k)
    (hd : d+d+1 ≤ b) :
    ((2:ℝ)*(↑(2*k:ℕ)+1))^(64*(2*k)) * ((d:ℝ)+1) * precision b ≤
      (1/(b:ℝ)^2)^2 := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
  have hp := b_pos h₂
  have hu : (d:ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (inverse_cube hv hb) hu
    (by positivity) (by positivity)) (p_pos h₂).le).trans
  rw [precision]
  field_simp
  exact le_rfl

theorem budget_norm (hb : 3 ≤ b) (hd : d+d+1 ≤ b) :
    normPrice d ≤ 2*(b:ℝ) := by
  unfold normPrice
  exact_mod_cast (show 2*(d+2) ≤ 2*b by omega)

theorem budget_short (hk : 1 ≤ k) (hv : (2*k+2)^64 ≤ v) (hb : b = v^k)
    (hd : d+d+1 ≤ b) :
    normPrice d ^ 2 * slotCost (2*k) b ≤ precision b ^ 2 := by
  have h₁ := budget_base hk hv hb
  have h₂ : 2 ≤ b := by omega
  have hp := b_pos h₂
  have hf : (4:ℝ)^(2*k) ≤ b := by exact_mod_cast budget_four hk hv hb
  have hn := budget_norm (by omega : 3 ≤ b) hd
  have ht : normPrice d ^ 2 * 4^(2*k) ≤ (b:ℝ)^4 := by
    apply (mul_le_mul (pow_le_pow_left₀ (normPrice_pos d).le hn 2) hf
      (by positivity) (by positivity)).trans
    have hc : (4:ℝ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
    exact (show (2*(b:ℝ))^2*b = 4*(b:ℝ)^3 by ring).trans_le
      ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (b:ℝ)^3)).trans_eq
        (pow_succ' (b:ℝ) 3).symm)
  rw [slotCost,inv_pow,← div_eq_mul_inv,← mul_div_assoc,Nat.cast_pow,precision]
  apply (div_le_div_of_nonneg_right ht (by positivity)).trans
  field_simp
  exact one_le_pow₀ (b_one h₂)

end LogRank.Grade
