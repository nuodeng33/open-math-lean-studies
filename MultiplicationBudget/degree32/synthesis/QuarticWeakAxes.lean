import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarticWeakAxes
variable {K : Type*} [Field K] [CharZero K]

def mixed (r a b P Q W y z : K) :=
    -r*(12*r^2*a*b-24*r^2*a*Q-24*r^2*b*P-2*r^2*W-27*r*a*z-27*r*b*y+
      18*r*P*z+18*r*Q*y+24*y*z)/6

theorem linear_ridge (r b P Q W : K) :
    mixed r 0 b P Q W 0 (4*r*b/3)=W*r^3/3 := by unfold mixed; ring

theorem quadratic_ridge (r a P Q W : K) :
    mixed r a 0 P Q W (4*r*a/3) 0=W*r^3/3 := by unfold mixed; ring

/-- On the normalized octic-head chart the native tenth remainder is the
    angle times the quadratic removed by the odd-residue guard. -/
theorem tenth_slot (r i b : K) (h : 4*b = -1+6*r-3*r^2) :
    i*(4-6*r+2*b) = -i*(3*r^2+6*r-7)/2 := by linear_combination (i/2)*h

#print axioms linear_ridge
#print axioms quadratic_ridge
#print axioms tenth_slot
end MF25.QuarticWeakAxes
