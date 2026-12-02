import Mathlib.Tactic.Ring

namespace MF25.QuarticRunawayConstant
variable {K : Type*} [CommRing K]

/-- The quotient and remainder before the first odd or even perturbation. -/
theorem base_division (z r b : K) :
    z^8=(z^3+r*z+b)*(z^5-r*z^3-b*z^2+r^2*z+2*r*b)
      +(b^2-r^3)*z^2-3*r^2*b*z-2*r*b^2 := by ring

/-- The actual z² and z slots in the quotient derivative. Its z² slot
    is twice b times the genuine lower shift j, independent of r. -/
theorem shift_division (z r b A k j : K) :
    let q := z^5-r*z^3-b*z^2+r^2*z+2*r*b
    let q1 := (2*A+k)*z^4-(r*A+r*k+j)*z^2-b*A*z+r^2*k+2*r*j
    (3*A+2*k)*z^7-((A+k)*z^2+r*k+j)*q =
      (z^3+r*z+b)*q1 +2*b*j*z^2+
      (A*(b^2-r^3)-(2*k-A)*r^3-3*r^2*j)*z-3*r^2*b*k-4*r*b*j := by
  dsimp
  ring

#print axioms base_division
#print axioms shift_division
end MF25.QuarticRunawayConstant
