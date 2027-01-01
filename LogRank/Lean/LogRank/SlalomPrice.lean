module

public import LogRank.SlalomPower

/-! Mass accounting for a repeatedly used left register. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {b : ℝ} {p n q j k : ℕ}

def allowance (b : ℝ) (p q : ℕ) : ℝ := b^(q*p) / b^p

theorem allowance_pos (hb : 0 < b) (p q : ℕ) : 0 < allowance b p q := by
  unfold allowance
  positivity

theorem allowance_succ (hb : 0 < b) (p q : ℕ) :
    allowance b p (q+1) = b^(q*p) := by
  rw [allowance, Nat.add_mul, Nat.one_mul, pow_add, mul_div_cancel_right₀ _ (by positivity)]

theorem charge (hb : 1 ≤ b) (hk : 0 < k) (p q : ℕ) :
    b^(k*p) * (allowance b p (q+1) * (1/b^(8*p)) / (1/b^p))^k / (1/b^p) ≤
      allowance b (p*k) q := by
  have hb₀ := zero_lt_one.trans_le hb
  rw [allowance_succ hb₀, allowance]
  have h : b^(q*p) * (1/b^(8*p)) / (1/b^p) = b^(q*p) / b^(7*p) := by
    rw [show 8*p = 7*p+p by omega, pow_add]
    field_simp
  rw [h, div_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc q, one_div, div_inv_eq_mul,
    ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
  simp only [← pow_add]
  apply pow_le_pow_right₀ hb
  have h₀ := Nat.le_mul_of_pos_right p hk
  rw [Nat.mul_comm k p, Nat.mul_assoc 7]
  omega

theorem final_mass (hb : 2 ≤ b) (hp : 4 ≤ p) : allowance b p 0 ≤ 1/16 := by
  rw [allowance, zero_mul, pow_zero]
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ b^p := (pow_le_pow_left₀ (by norm_num) hb _).trans
      (pow_le_pow_right₀ (by linarith only [hb]) hp)

end LogRank.Slalom
