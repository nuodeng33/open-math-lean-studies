import TiltInverseReverse

namespace TiltInverse

open LinearMap

theorem two_gaps {x y a b : ℚ}
    (h : b*y*(x-1) = a*(y-1)) (g : a*x*(y-1) = b*(x-1)) :
    b*(x-1)*(x*y-1)=0 := by
  calc
    _ = x*(b*y*(x-1))-b*(x-1) := by ring
    _ = a*x*(y-1)-b*(x-1) := by rw [h]; ring
    _ = 0 := by rw [g,sub_self]

theorem both {z : ℚ} {a b : ℕ} (hz : z ≠ 0) (ho : z ≠ 1)
    (ha : 0 < a) (hb : 0 < b) (h : coeff z (a+b) a = 0)
    (g : coeff z (a+b) b = 0) : z^a = 1 ∨ z^(a+b) = 1 := by
  rw [Nat.add_comm] at g
  have t := two_gaps (if_zero hz ho ha h) (if_zero hz ho hb g)
  rw [← pow_add,mul_assoc] at t
  have bi : (b : ℚ) ≠ 0 := by positivity
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp t).resolve_left bi

end TiltInverse
