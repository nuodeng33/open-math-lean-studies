import TateRackInjection

namespace TateRack

variable {q i k : ℕ} {t : ℝ}

theorem scale_formula (hi : 2 ≤ i) (Q t : ℝ) :
    (3 * Q * t^2)^i * 2^(i-2) = (3^i * 2^(i-2) * (Q*t^i)^2) * Q^(i-2) := by
  have hq : Q^i = Q^2 * Q^(i-2) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [mul_pow, mul_pow, hq, ← pow_mul, Nat.mul_comm 2 i, pow_mul]
  ring

theorem scaled (hi : 2 ≤ i)
    (hsm : 3^i * 2^(i-2) * ((q:ℝ)*t^i)^2 ≤ 2) :
    (3 * (q:ℝ) * t^2)^i ≤ 2 * ((q : ℝ)/2)^(i-2) := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), scale_formula hi]
  exact mul_le_mul_of_nonneg_right hsm (by positivity)

theorem safe (hi : 2 ≤ i)
    (hsm : 3^i * 2^(i-2) * ((q:ℝ)*t^i)^2 ≤ 2)
    (hs : 6*t^2 ≤ 1) (hi' : (i:ℝ) ≤ q*t^2)
    (hk : (k:ℝ) ≤ 2*q*t^2) :
    starts q k ≤ finishes q i k := by
  have hw : (k:ℝ)+i ≤ 3*q*t^2 := by linarith
  apply half_size hi _ ((pow_le_pow_left₀ (by positivity) hw i).trans (scaled hi hsm))
  have he : (2:ℝ) * (k+i:ℝ) ≤ q := by
    have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)
    linarith
  exact_mod_cast he

end TateRack
