import Mathlib.Tactic

namespace MF25.BinaryNonunitB

/-- The two linear valuation balances force the octic scale. -/
theorem scale {d n : ℤ} (weak : d < n → 2*n-d=d)
    (strong : n < d → n ≤ 2*n-d) : d=n := by omega

/-- On the admissible torus the two coupled characteristic-two high rows
recover both auxiliary coefficients, with no square-root choice. -/
theorem coupled {K : Type*} [Field K] [CharP K 2] (a z c h : K)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (r₅ : c^2*(a^3+h+a^2*z)=0) (r₃ : c*(c*a^2+z*(a^3+h))=0) :
    h=a^3+a^2*z ∧ c=z^2 := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  have eq₅ := (mul_eq_zero.mp r₅).resolve_left (pow_ne_zero 2 hc)
  have eq₃ := (mul_eq_zero.mp r₃).resolve_left hc
  have first : h=a^3+a^2*z := by linear_combination eq₅-(a^3+a^2*z)*two
  refine ⟨first, ?_⟩
  have eq : a^2*(c-z^2)=0 := by linear_combination eq₃-z*eq₅
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 ha))

/-- The terminal row does not vanish on the whole two-dimensional torus. -/
theorem terminal {K : Type*} [Field K] {a z : K} (ha : a ≠ 0) (hz : z ≠ 0) :
    a^4*z^3 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hz)

end MF25.BinaryNonunitB
#print axioms MF25.BinaryNonunitB.scale
#print axioms MF25.BinaryNonunitB.coupled
#print axioms MF25.BinaryNonunitB.terminal
