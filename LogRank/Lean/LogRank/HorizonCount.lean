module

public import LogRank.HorizonBase
public import LogRank.GradeBudget

/-! A shift of scaling between the probe and the final fit cuts the number of splits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Grade
open Rounds
variable {v b n : ℕ}
set_option exponentiation.threshold 70000

def cap (k : ℕ) := (k-10)/9

theorem cap_le (hk : 1 ≤ k) : cap k+1 ≤ 2*k := by unfold cap; omega

theorem cap_zero : cap k = 0 ↔ k ≤ 18 := by unfold cap; omega

def target (b : ℕ) := (1:ℝ)/b^6

theorem relax (h : 2 ≤ b) : precision b ≤ target b := by
  unfold precision target
  have := b_pos h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (b_one h) (by decide))

theorem threshold (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (h : Need k ((v:ℝ)^28) (target b) n) : n ≤ cap k+1 := by
  have h' : 2*(k:ℝ) ≤ v := by exact_mod_cast budget_horizon (budget_relax hv)
  have h₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := budget_v (budget_relax hv); omega)
  have h₀ := zero_lt_one.trans_le h₁
  have ht : 2*(k:ℝ)/(v:ℝ)^28 ≤ 1/(v:ℝ)^27 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ' _ 27]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  suffices 9*n < k by unfold cap; omega
  by_contra! hn
  apply h.not_ge
  apply (pow_le_pow_left₀ (by positivity) ht _).trans
  rw [target,hb,Nat.cast_pow,div_pow,one_pow,← pow_mul,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by omega))

theorem horizon_fee (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hd : d+d+1 ≤ b) :
    normPrice d ^ 2 * slotCost (cap k+1) b ≤ (target b)^2 := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk (budget_relax hv) hb)
  refine le_trans ?_ ((budget_short hk (budget_relax hv) hb hd).trans
    (pow_le_pow_left₀ (p_pos h₂).le (relax h₂) _))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold slotCost
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (cap_le hk)) (sq_nonneg _)

end LogRank.Horizon
