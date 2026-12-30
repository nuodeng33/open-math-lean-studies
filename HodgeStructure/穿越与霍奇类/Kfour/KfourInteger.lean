import KfourUpper
import Mathlib.Data.Rat.Cast.CharZero

namespace Kfour

theorem consecutive (x : ℤ) : 2 ∣ x^2-x := by
  have h : 2 ∣ x ∨ 2 ∣ x-1 := by omega
  rw [show x^2-x=x*(x-1) by ring]
  exact h.elim (fun t => dvd_mul_of_dvd_left t _) (fun t => dvd_mul_of_dvd_right t _)

theorem square_parity (a m : ℤ) :
    (2 ∣ (a*m)^2-a) ↔ (2 ∣ a*(1-m)) := by
  have h := consecutive (a*m)
  rw [mul_sub,mul_one]
  omega

theorem read_ten {c : ℚ} {l z : ℤ}
    (h : 25*c = l) (k : 45*c = 2*z) : 10 ∣ l := by
  have he : (9:ℚ) * l = 10*z := by linear_combination 5*k - 9*h
  have hz : 9*l = 10*z := by exact_mod_cast he
  omega

theorem cancel_half {m a u : ℤ}
    (hp : 2 ∣ (a*m)^2-a)
    (he : 2*m ∣ 2*u + m*a*(1+5*m)) : m ∣ u := by
  obtain ⟨k,hk⟩ := (square_parity a m).mp hp
  obtain ⟨j,hj⟩ := he
  refine ⟨j-k-3*a*m,?_⟩
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination hj - m*hk

end Kfour
