import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarticWeakGap
variable {K : Type*} [Field K] [CharZero K]

/-- Critical cancellation of the high Phi row independent of both angle heads. -/
theorem high_gap (a b u v W : K) (h : W/3+10*a*b=8*u*v/9) :
    25*a*b/4-5*u*v/6+5*W/24 = -5*u*v/18 := by linear_combination (5/8:K)*h

/-- In the exceptional radial shape the mixed remainder is a nonzero cube. -/
theorem mixed_cubic (z r b : K) :
    let q := z^5-r*z^3-b*z^2+r^2*z+2*r*b
    z^6-z*q/3 = (z^3+r*z+b)*(2*z^3/3-r*z/3-b/3)+b^2/3 := by dsimp; ring

/-- Restriction to the component with the linear low move vanishing. -/
theorem one_component (r a c : K) (gap : 2*c*(r+a-1/3)=5/18)
    (vanish : 5*a/4-5/8+c/2=0) :
    (r-a)*9*(1-2*a)=4*(3*a-1)^2 := by
  linear_combination (18/5:K)*gap-(72/5:K)*(r+a-1/3)*vanish

#print axioms high_gap
#print axioms mixed_cubic
#print axioms one_component
end MF25.QuarticWeakGap
