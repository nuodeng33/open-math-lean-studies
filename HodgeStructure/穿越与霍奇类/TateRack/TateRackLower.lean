import TateRackFirst

namespace TateRack

theorem thick (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    have h : (1+x)*(1-((n:ℝ)+1)*x) ≤ 1-n*x := by
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ih

theorem twice {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : 2*n*x ≤ 1) :
    (1+x)^n ≤ 2 := by
  have h : (1:ℝ)/2 ≤ 1-n*x := by linarith
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (1+x)^n by positivity)
  linarith only [hm, thick n hx]

theorem comparison {q : ℕ} {t u : ℝ}
    (hu : 0 ≤ u) (hn : 2*q*u ≤ 1) :
    (1+t^2+u)^q ≤ 2*(1+t^2)^q := by
  calc
    _ ≤ ((1+u)*(1+t^2))^q := pow_le_pow_left₀ (by positivity)
          (by nlinarith [mul_nonneg hu (sq_nonneg t)]) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (twice hu hn) (by positivity)

end TateRack
