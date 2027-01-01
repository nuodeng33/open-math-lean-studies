import LegendreGridWitness

namespace LegendreGrid

theorem cost_growth {p q : ℕ} (hp : 36 ≤ p) (h : expensive p q) :
    p ^ p ≤ 256 ^ p * q ^ 4 := by
  have hhalf : (p : ℤ) ≤ 2 * ((p : ℤ) - 18) := by omega
  have ht : 1 + (p : ℤ) ≤ (2 : ℤ) ^ p := by
    exact_mod_cast (show 1 + p ≤ 2 ^ p by have := Nat.lt_two_pow_self (n := p); omega)
  have hq : (2 * (q : ℤ)) ^ 2 * 4 ^ (p - 2) ≤ 4 ^ p * (q : ℤ)^2 := by
    have he : (4 : ℤ) ^ (p - 2 + 1) ≤ 4 ^ p :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at he
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (q : ℤ))]
  suffices (p : ℤ) ^ p ≤ 256 ^ p * (q : ℤ) ^ 4 by exact_mod_cast this
  calc
    _ ≤ (2 * ((p : ℤ) - 18)) ^ p := pow_le_pow_left₀ (by omega) hhalf p
    _ = (2 : ℤ) ^ p * ((p : ℤ) - 18) ^ p := mul_pow _ _ _
    _ ≤ 2 ^ p * (2 ^ p * (((2 * (q : ℤ)) ^ 2 * 4 ^ (p-2)) * (1 + (p : ℤ))) ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 2 ^ p * (2 ^ p * ((4 ^ p * (q : ℤ)^2) * 2 ^ p) ^ 2) := by
      gcongr
    _ = _ := by
      rw [show (256 : ℤ) = 2 ^ 8 by norm_num, show (4 : ℤ) = 2 ^ 2 by norm_num,
        pow_right_comm (2 : ℤ) 8 p, pow_right_comm (2 : ℤ) 2 p]
      ring

end LegendreGrid
