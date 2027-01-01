import LumenSize
import Mathlib.Tactic.Ring

namespace KSLumen

theorem two_ends {r u : ℕ} (hr : 28 ≤ r)
    (h : (r-14)*(r-13) ≤ 2*u) : r*r ≤ 8*u := by
  have h0 : r ≤ 2*(r-14) := by omega
  have h1 : r ≤ 2*(r-13) := by omega
  have e := Nat.mul_le_mul h0 h1
  calc
    r*r ≤ 2*(r-14)*(2*(r-13)) := e
    _ = 4*((r-14)*(r-13)) := by ring
    _ ≤ 8*u := by omega

theorem compare {r u c : ℕ} (hr : 28 ≤ r)
    (h : (r-14)*(r-13) ≤ 2*u) (ha : u ≤ c*r) :
    u ≤ 8*c*c := by
  by_cases hz : u = 0
  · rw [hz]
    exact Nat.zero_le _
  have hq := two_ends hr h
  have hs : u*u ≤ 8*c*c*u := by
    calc
      _ ≤ c*r*(c*r) := Nat.mul_le_mul ha ha
      _ = c*c*(r*r) := by ring
      _ ≤ c*c*(8*u) := Nat.mul_le_mul_left _ hq
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hs (Nat.pos_of_ne_zero hz)

theorem no_wedge {m k r u : ℕ}
    (hm : 90 ≤ m) (hk : m < 6*k) (hk' : 2*k ≤ m)
    (hi : m.choose k ≤ u)
    (hr : 28 ≤ r) (h : (r-14)*(r-13) ≤ 2*u) (ha : u ≤ 24*m*r) :
    False := by
  have h0 := compare hr h ha
  have h1 := fifth hm
  have h2 := fifth_le (m := m) (k := k) (by omega) (by omega)
  have h3 : 8*(24*m)*(24*m) = 4608*m*m := by ring
  omega

theorem no_spin {l r u : ℕ}
    (hl : 89 ≤ l) (hi : 2^(l-1) ≤ u)
    (hr : 28 ≤ r) (h : (r-14)*(r-13) ≤ 2*u) (ha : u ≤ 16*l*r) :
    False := by
  have h0 := compare hr h ha
  have h1 := spin_size hl
  have h3 : 8*(16*l)*(16*l) = 2048*l*l := by ring
  omega

end KSLumen