import RootWindowAlign

namespace RootWindow

open Finset
open scoped Classical

theorem budget {N a b d s X Y Z : ℕ}
    (hn : N = a + b + d + 2*s)
    (hy : Y ≤ 2*a + b + d + 3*s) (hz : Z + X ≤ Y) :
    Z + X + (b+d+s) ≤ 2*N := by omega

theorem overshoot {N c X Z : ℕ} (hs : Z + X + c ≤ 2*N)
    (hx : N < X) : Z + (c+1) ≤ N := by omega

theorem odd_payment (c : ℕ) : ¬ 3 ∣ (2:ℕ)^c := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ]
    intro h
    rcases Nat.Prime.dvd_mul (by decide : Nat.Prime 3) |>.mp h with l | r
    · exact ih l
    · exact (by decide : ¬3 ∣ (2:ℕ)) r

end RootWindow
