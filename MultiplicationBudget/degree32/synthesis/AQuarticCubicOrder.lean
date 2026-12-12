import Mathlib.Tactic.LinearCombination

namespace MF25.AQuarticCubicOrder

variable {R : Type*} [CommRing R] {z A t i : R}

/-- Eliminate A by multiplying the first congruence by t. -/
theorem cubic_dvd (ha : z ∣ 2*A + t^2) (ht : z ∣ A*t) : z ∣ t^3 := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, ht⟩ := ht
  refine ⟨a*t - 2*b, ?_⟩
  linear_combination t*ha - 2*ht

/-- The correction term is explicit and needs neither cancellation nor
an inverse of 2. -/
theorem quadratic_form (ha : z ∣ 2*A + t^2) (hz : z = t^3*i) :
    ∃ r : R, 2*A = t^2*(-1 + t*r) := by
  obtain ⟨a, ha⟩ := ha
  subst z
  refine ⟨i*a, ?_⟩
  linear_combination ha

theorem order_identity {vz vt vA vK : ℤ} (hz : vz = 3*vt) (ha : vA = 2*vt)
    (hk : vK = 2*vA - vz) : vK = vt := by
  omega

theorem quadratic_equation {h k H U W B : R} (hp : h*k = H) (hs : U*h + W*k = B) :
    U*h^2 - B*h + W*H = 0 := by
  linear_combination h*hs - W*hp

/-- A distinct second root determines the weighted companion coordinate. -/
theorem companion [IsDomain R] {h h' k H U W B : R}
    (hp : h*k = H) (hs : U*h + W*k = B)
    (hr : U*h'^2 - B*h' + W*H = 0) (hn : h' ≠ h) : U*h' = W*k := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hr - h'*hs + W*hp

#print axioms cubic_dvd
#print axioms quadratic_form
#print axioms order_identity
#print axioms quadratic_equation
#print axioms companion

end MF25.AQuarticCubicOrder
