import Mathlib.Tactic

namespace MF25.BinaryWeight32
variable {K : Type*} [Field K]

theorem unit_forced (a b l : K) (ha : a ≠ 0) (h : b*l=a^2) : b ≠ 0 ∧ l ≠ 0 := by
  have hn : b*l ≠ 0 := h ▸ pow_ne_zero 2 ha
  exact mul_ne_zero_iff.mp hn

theorem last_witt (a t h l z : K) (ha : a ≠ 0) (hl : l ≠ 0)
    (f5 : a^4*(h+a*z)=0) (f3 : a^4*l+t*(h+a*z)=0) : False := by
  have hn := (mul_eq_zero.mp f5).resolve_left (pow_ne_zero _ ha)
  rw [hn,mul_zero,add_zero] at f3
  exact mul_ne_zero (pow_ne_zero _ ha) hl f3

end MF25.BinaryWeight32
#print axioms MF25.BinaryWeight32.unit_forced
#print axioms MF25.BinaryWeight32.last_witt
