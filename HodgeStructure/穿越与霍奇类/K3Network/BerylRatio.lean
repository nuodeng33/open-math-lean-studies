import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KSBeryl

theorem ramification {r s D u : ℕ} (hr : 1000 ≤ r)
    (st : s ≤ 2*r-1) (rd : (r-1)*D ≤ 2*(s*u)) :
    999*D ≤ 4000*u := by
  have h : 999*r ≤ 1000*(r-1) := by omega
  have h' : s ≤ 2*r := by omega
  apply le_of_mul_le_mul_left _ (show 0 < r by omega)
  nlinarith only [Nat.mul_le_mul_right D h, Nat.mul_le_mul_right u h',rd]

theorem slope_scale {r D u l : ℕ} (hr : 1000 ≤ r) (hl : 90 ≤ l)
    (bound : 999*D ≤ 4000*u) (rat : 5*u ≤ 36*l*r) :
    9*r + 2*D + 18 ≤ 58*l*r := by
  nlinarith only [hr,bound,rat,Nat.mul_le_mul_right r hl]

theorem spin_scale {r D u l : ℕ} (hr : 1000 ≤ r) (hl : 89 ≤ l)
    (bound : 999*D ≤ 4000*u) (rat : u ≤ 8*l*r) :
    9*r + 2*D + 18 ≤ 65*l*r := by
  nlinarith only [hr,bound,rat,Nat.mul_le_mul_right r hl]

theorem wedge_limit {r u l : ℕ}
    (rat : 5*u ≤ 36*l*r) (cf : 30*r^2 ≤ 64*u*(58*l)^3) :
    u ≤ 22000000*l^5 := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · omega
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [Nat.pow_le_pow_left rat 2, Nat.mul_le_mul_left (l^2) cf,
    Nat.zero_le (u*l^5)]

theorem spin_limit {r u l : ℕ}
    (rat : u ≤ 8*l*r) (cf : 30*r^2 ≤ 64*u*(65*l)^3) :
    u ≤ 38000000*l^5 := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · omega
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [Nat.pow_le_pow_left rat 2, Nat.mul_le_mul_left (l^2) cf,
    Nat.zero_le (u*l^5)]

end KSBeryl