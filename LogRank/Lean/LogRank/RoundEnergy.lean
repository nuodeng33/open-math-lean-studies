module

public import LogRank.FixedWidths

/-! For fixed word lengths the total loss remains polynomial in
the common scale with an absolute exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


set_option exponentiation.threshold 10000

def liftedSize : ℕ → ℕ → ℕ → ℕ
  | 0,_,c => c
  | m+1,k,c => liftedSize m (4*k) (roundsSize (2*k) (2*k) c)

def lastLength : ℕ → ℕ → ℕ
  | 0,k => k
  | m+1,k => lastLength m (4*k)

theorem initial_size (h : k ≤ b^m) (hb : 2 ≤ b) : k+1 ≤ b^(m+1) := by
  have hp := Nat.one_le_pow m b (by omega)
  rw [pow_succ]
  have := Nat.mul_le_mul_left (b^m) hb
  omega

theorem start_price (h : k ≤ b^m) (hb : 2 ≤ b) :
    4*((k:ℝ)+1)^2 ≤ ((b:ℝ)^(m+1+10))^2 := by
  have hl : 2 ≤ (b:ℝ)^10 := by
    have ha : 2 ≤ (b:ℝ) := by exact_mod_cast hb
    exact ha.trans (le_self_pow₀ (b_one hb) (by decide))
  have hk : (k:ℝ)+1 ≤ (b:ℝ)^(m+1) := by exact_mod_cast initial_size h hb
  rw [pow_add _ (m+1) 10,show (4:ℝ) = 2^2 by norm_num,← mul_pow,mul_comm (2:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hk hl (by norm_num) (by positivity)) _

theorem degree_energy {x a : ℝ} (hx : x ≤ ((b:ℝ)^m)^2)
    (ha : a = (b:ℝ)^m) (hb : 2 ≤ b) :
    a⁻¹^2 * x ≤ 1 := by
  have hp := b_pos hb
  rwa [ha,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]

theorem unscale_energy {x : ℝ} (hb : 2 ≤ b) (hm : 0 < m)
    (hx : x ≤ 1/(b:ℝ)^2) : ((b:ℝ)^m)^2 * x ≤ ((b:ℝ)^(m-1))^2 := by
  have hp := b_pos hb
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have h : (b:ℝ)^m = (b:ℝ)^(m-1)*b := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [h,mul_pow,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end LogRank.Rounds
