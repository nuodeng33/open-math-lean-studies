import Mathlib.Tactic

namespace MF25.ReflectionDeep

/-- Adding the equations in pairs eliminates U, V and W without division. -/
theorem eliminate_auxiliaries {R : Type*} [CommRing R]
    (a x F G J K L h l k U V W : R)
    (hF : 2 * F = x * K - U) (hG : 2 * G = x * L - V)
    (hJ : 2 * J = x * (h + l * K + k * L) - W)
    (hu : (a - 1) * F = U) (hv : (a - 1) * G = V)
    (hw : (a - 1) * J + a * (K * G + L * F) = W) :
    (a + 1) * F = x * K ∧ (a + 1) * G = x * L ∧
    (a + 1) * J + a * (K * G + L * F) = x * (h + l * K + k * L) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hF + hu
  · linear_combination hG + hv
  · linear_combination hJ + hw

/-- At a = -1 the last two reduced equations suffice for arbitrary h. -/
theorem negative_one {R : Type*} [Field R] (a x F G J K L h l k : R)
    (ha : a = -1) (hL : L ≠ 0) (hg : (a + 1) * G = x * L)
    (hj : (a + 1) * J + a * (K * G + L * F) = x * (h + l * K + k * L)) :
    x = 0 ∧ K * G + L * F = 0 := by
  have hx : x = 0 := (mul_eq_zero.mp (show x * L = 0 by rw [← hg, ha]; ring)).resolve_right hL
  rw [ha, hx] at hj
  exact ⟨hx, by linear_combination -hj⟩

theorem vanishing_K {R : Type*} [Field R] [CharZero R] (a h K L : R)
    (hah : a * h = 0) (ha : a ≠ 0) (he : 24 * h - 15 * K * L = 0)
    (hL : L ≠ 0) : K = 0 := by
  have hh := (mul_eq_zero.mp hah).resolve_left ha
  have hKL : K * L = 0 := by linear_combination (24 * hh - he) / 15
  exact (mul_eq_zero.mp hKL).resolve_right hL

#print axioms eliminate_auxiliaries
#print axioms negative_one
#print axioms vanishing_K

end MF25.ReflectionDeep
