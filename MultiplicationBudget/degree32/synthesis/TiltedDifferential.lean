import Mathlib.Tactic

namespace MF25.TiltedDifferential

/-- The division-free identity after differentiating the factored even identity
and multiplying the original odd congruence by y² D'. -/
theorem differential {K : Type*} [CommRing K]
    (y d dp p pp wk o e k ko q : K)
    (even : y^16=d*p+k)
    (deriv : 16*y^15=dp*p+d*pp+wk)
    (odd : e*y^14=p*o+d*q+ko) :
    y*(16*k-y*wk)*o-(e*k-y^2*ko)*dp =
      d*(y^2*pp*o-y*16*p*o+e*p*dp-y^2*q*dp) := by
  linear_combination (e*dp-16*y*o)*even + y^2*o*deriv - y^2*dp*odd

/-- Top coefficients of the new congruence vanish before the shape is fixed. -/
theorem leading {K : Type*} [Field K] [CharZero K] (e : K) :
    let b := 1+e/4
    let χ := (5*b-e)/2
    let p₄ := (e-b)/2
    let p₃ := -b/2
    12*p₄-6*(e-b)=0 ∧
      12*p₃+13*p₄-6*(e-χ)+(5/2)*(e-b)=0 := by dsimp; constructor <;> ring

/-- In the exceptional root packets the two remaining roots have ratio ±i. -/
theorem quarter_pair {K : Type*} [Field K] [CharZero K] {r s : K}
    (h : (r+s)^2=1/4) (orthogonal : r^2+s^2=0) : 8*r*s=1 := by
  linear_combination 4*h-4*orthogonal

end MF25.TiltedDifferential
#print axioms MF25.TiltedDifferential.differential
#print axioms MF25.TiltedDifferential.leading
#print axioms MF25.TiltedDifferential.quarter_pair
