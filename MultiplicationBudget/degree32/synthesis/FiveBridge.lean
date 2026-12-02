import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-! Polynomial arithmetic used in the two five-variable charts and the exceptional
cusp calculation. The valuation and residue arguments are proved in five-audit.md. -/

namespace MF25.FiveBridge

variable {K : Type*} [CommRing K]

def cubicResidue (A B chi k ell : K) : K :=
  chi - A*ell - B*k + 2*k*ell

theorem complement_residue (A B chi k ell : K) :
    cubicResidue A B chi (A-k) (B-ell) = cubicResidue A B chi k ell := by
  unfold cubicResidue
  ring

theorem prefix_guard (A B chi k ell : K) :
    chi + 2*(A+k)*(B+ell) - 3*A*(B+ell) - 3*B*(A+k) + 4*A*B =
    cubicResidue A B chi k ell := by
  unfold cubicResidue
  ring

theorem lambda_bridge (A B k ell t6 t5 tau : K) :
    (tau + A*t5 + B*t6) + ((A+k)-2*A)*t5 + ((B+ell)-2*B)*t6 =
    tau + k*t5 + ell*t6 := by ring

/-- The cubic vector after reduction by the monic octic cannot vanish with
a nonzero prefix guard. Uses only the three nonpivot coefficients. -/
theorem cubic_detect (A B chi k ell : K)
    (z6 : 2*k-A=0) (z5 : 2*ell-B=0) (z3 : 2*k*ell-chi=0) :
    cubicResidue A B chi k ell = 0 := by
  unfold cubicResidue
  linear_combination ell*z6 + k*z5 - z3

/-- Replace the divisor by B+K in the first two Euclidean remainder digits.
Degree bounds that make the right-hand side a remainder are in the text. -/
theorem remainder_transport (b k v j e a r : K)
    (division : e-k*j+k^2*v = b*a+r) :
    b^2*v+b*j+e = (b+k)*((b-k)*v+j+a) + (r-k*a) := by
  linear_combination division

/-- If u has weight 3m and t weight 2m, all monomials in the x^9
lower-order error have weight strictly below 6m. -/
theorem cusp_lower (m : ℤ) (hm : 0 < m) :
    0 < 6*m ∧ 3*m < 6*m ∧ 2*m < 6*m ∧ 4*m < 6*m ∧ 5*m < 6*m := by omega

/-- The middle coefficient in the normalized even octic. -/
theorem even_octic (t a : K) :
    (t^2+(a+1)*t)*(t^2+a*t) = t^4+(2*a+1)*t^3+a*(a+1)*t^2 := by ring

/-- Removal of both operand constants at the degree-twelve gate. -/
theorem stripped_gate (a b a0 b0 : K) :
    a*b = (a-a0)*(b-b0) + a0*(b-b0) + b0*(a-a0) + a0*b0 := by ring

/-- The affine readout restoring all constants of the last gate. -/
theorem even_readout (d d0 g s k : K) :
    d*(g+s+k) = (g+s)*(d-d0) + d0*g+d0*s+k*(d-d0)+d0*k := by ring

#print axioms MF25.FiveBridge.even_readout
#print axioms MF25.FiveBridge.prefix_guard
#print axioms MF25.FiveBridge.cubic_detect
#print axioms MF25.FiveBridge.remainder_transport

end MF25.FiveBridge
