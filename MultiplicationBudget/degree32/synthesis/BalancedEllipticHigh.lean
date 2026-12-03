import Mathlib.Tactic

namespace MF25.BalancedEllipticHigh

/-- Recover the normalization from a nonzero element of weight one. -/
theorem slope_gauge {F : Type*} [Field F] (q s : F) (hq : q ≠ 0) (hs : s ≠ 0) :
    s/(s/q^2)^9 = (q/(s/q^2)^4)^2 := by
  field_simp

/-- The two high gap constraints combine into a split product with an
explicit right side. All coefficients are in the original constants field. -/
theorem product_gap {F : Type*} [Field F] [CharZero F] (A B u v q s h n W : F)
    (first : h*q^2 + 2*W + 2*u*v/3 - n*s-3*h*s^2/4 = 0)
    (second : 2*q^2=4*B*u+4*A*v-n-3*h*s/2) :
    (u+3*h*A)*(v+3*h*B) =
      9*h^2*A*B-3*W+3*h*n/4+9*h^2*s/8+3*n*s/2+9*h*s^2/8 := by
  linear_combination 3/2*first -3*h/4*second

/-- A split two-root chart gives this Weierstrass equation on X ≠ 0. -/
theorem cubic_equation {F : Type*} [Field F] (x q d D : F)
    (h : x^2-(q^2-d)*x+D=0) : (q*x)^2=x*(x^2+d*x+D) := by
  linear_combination -x*h

/-- Norm of a linear coordinate in the two-sheet algebra; also valid
on a repeated-root fibre. -/
theorem pair_norm {R : Type*} [CommRing R] (x y a b d q D : R)
    (s : x+y=q^2-d) (p : x*y=D) :
    (a+b*x)*(a+b*y)=a^2+a*b*(q^2-d)+D*b^2 := by
  linear_combination a*b*s+b^2*p

/-- The split-gap relation for unscaled generic targets. -/
theorem general_gap {F : Type*} [Field F] [CharZero F]
    (u v κ l ξ q h n s W : F) (hξ : ξ ≠ 0)
    (gap : h*q^2+2*W+2*u*v/3-n*s-3*h*s^2/4=0)
    (slope : -2*ξ*q^2=n+3*h*s/2+κ*v+l*u) :
    (u-3*h*κ/(4*ξ))*(v-3*h*l/(4*ξ)) =
     9*h^2*κ*l/(16*ξ^2)-3*W+3*h*n/(4*ξ)+9*h^2*s/(8*ξ)+3*n*s/2+9*h*s^2/8 := by
  linear_combination (norm := (field_simp [hξ]; ring)) (3/2)*gap + (3*h/(4*ξ))*slope

theorem generic_pole_budget : 2*16+2*(22-2)=72 := by decide
/-- The common octic-constant term cancels from the linear combination
of the two true low displacements, before any valuation estimate. -/
theorem common_shift {K : Type*} [CommRing K] (v u q y z E H t : K)
    (hy : q*y=E+t*u) (hz : q*z=H+t*v) : q*(v*y-u*z)=v*E-u*H := by
  linear_combination v*hy-u*hz
#print axioms common_shift
#print axioms general_gap
#print axioms generic_pole_budget
#print axioms slope_gauge
#print axioms product_gap
#print axioms cubic_equation
#print axioms pair_norm
end MF25.BalancedEllipticHigh
