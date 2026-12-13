import Mathlib.Tactic

namespace MF25.ANineHeight

/-- The leading coefficient is nonzero for every natural n, including n ≥ 10. -/
theorem recurrence_zero {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (c1 c2 c3 x z y w : K)
    (he : 2*((n : K)+1)*w + (2*(n : K)-1)*c1*y +
      (2*(n : K)-4)*c2*z + (2*(n : K)-7)*c3*x = 0)
    (hx : x = 0) (hz : z = 0) (hy : y = 0) : w = 0 := by
  rw [hx, hz, hy, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at he
  have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero hn)

theorem degree_bound (l : ℕ) (hl : 130 ≤ l) (hu : 6*l + 6*9*10 ≤ 10*11*12) :
    l = 130 := by omega

theorem unique_coordinate {K : Type*} [Field K] (B v R0 : K) (hv : v ≠ 0) :
    ∃! R : K, 2*B - v*(R-R0) = 0 := by
  refine ⟨2*B/v + R0, ?_, ?_⟩
  · dsimp only
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hv, sub_self]
  · intro R he
    apply sub_eq_iff_eq_add.mp
    rw [eq_div_iff hv, mul_comm]
    exact (sub_eq_zero.mp he).symm

end MF25.ANineHeight
