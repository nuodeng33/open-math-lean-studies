import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

namespace Kfour

def price (m : ℕ) : ℤ := (Nat.gcd m 10 : ℤ)

theorem low_even (m : ℕ) : (2:ℤ) ∣ price m * (1-(m:ℤ)) := by
  by_cases h : 2 ∣ m
  · have e : 2 ∣ Nat.gcd m 10 := Nat.dvd_gcd h (by decide)
    have d : (2:ℤ) ∣ price m := by unfold price; exact_mod_cast e
    exact dvd_mul_of_dvd_left d _
  · have he : (2:ℤ) ∣ 1-(m:ℤ) := by omega
    exact dvd_mul_of_dvd_right he _

theorem residue {a m Q : ℤ} (h : (Int.gcd m 10 : ℤ) ∣ a*Q) :
    ∃ s t j : ℤ, a*Q+30*s+100*t=m*j := by
  obtain ⟨y,hy⟩ := h
  refine ⟨3*Int.gcdB m 10*y,-Int.gcdB m 10*y,Int.gcdA m 10*y,?_⟩
  rw [hy,Int.gcd_eq_gcd_ab]
  ring

theorem price_suffices (m : ℕ) (q : ℤ) :
    ∃ s t j k : ℤ, price m * q+30*s+100*t = (m:ℤ)*j ∧ price m*(1-m) = 2*k := by
  have hd : (Int.gcd m 10 : ℤ) ∣ price m*q := by
    simp [price,Int.gcd]
  obtain ⟨s,t,j,hj⟩ := residue hd
  obtain ⟨k,hk⟩ := low_even m
  exact ⟨s,t,j,k,hj,hk⟩

end Kfour
