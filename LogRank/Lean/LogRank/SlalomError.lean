module

public import LogRank.SlalomPrice

/-! The geometric error budget allows many copies and approximate sketches on both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {b : ℝ} {p n q j k : ℕ}

def tolerance (p k j : ℕ) : ℝ := 2^((k+6)*j) / (2:ℝ)^p

theorem tolerance_pos (p k j : ℕ) : 0 < tolerance p k j := by
  unfold tolerance
  positivity

theorem tolerance_ge (h : p ≤ n) (k j : ℕ) :
    1 / (2:ℝ)^n ≤ tolerance p k j := by
  unfold tolerance
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))

theorem tolerance_step (hb : 2 ≤ b) (h : p ≤ n) (k j : ℕ) :
    (2:ℝ)^k * (1/2^n + 2*(2*(2/2^n) +
      4*((1/b^(22*n))/(1/b^(8*n))+(tolerance p k j+1/b^n)))) + 1/b^n ≤
      tolerance p k (j+1) := by
  have hb₀ : 0 < b := by linarith
  have he := tolerance_ge h k j
  have h₁ : 1/b^n ≤ tolerance p k j :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) hb n)).trans he
  have h₂ : (1/b^(22*n))/(1/b^(8*n)) ≤ tolerance p k j := by
    rw [show 22*n = 14*n+8*n by omega, pow_add,
      show 1/(b^(14*n) * b^(8*n))/(1/b^(8*n)) = 1/b^(14*n) by field_simp]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith only [hb]) (show n ≤ 14*n by omega))).trans h₁
  have h₃ : 2/2^n ≤ 2*tolerance p k j := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  have h₄ := le_mul_of_one_le_left
    (tolerance_pos p k j).le (show (1:ℝ) ≤ 2^k from one_le_pow₀ (by norm_num))
  rw [show tolerance p k (j+1) = 2^k * (64 * tolerance p k j) by
    rw [tolerance, tolerance, Nat.mul_succ, pow_add, pow_add (2:ℝ) k 6]
    ring]
  have hh : 1/2^n + 2*(2*(2/2^n) + 4*((1/b^(22*n))/(1/b^(8*n)) +
      (tolerance p k j+1/b^n))) ≤ 63*tolerance p k j := by
    linarith only [he,h₁,h₂,h₃,tolerance_pos p k j]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^k),h₁,h₄]

theorem final_error (hp : (k+6)*j+4 ≤ p) : tolerance p k j ≤ 1/16 := by
  rw [tolerance, div_le_div_iff₀ (by positivity) (by norm_num), one_mul,
    show (16:ℝ) = 2^4 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hp

end LogRank.Slalom
