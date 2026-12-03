import Mathlib.Tactic

namespace MF25.TiltedFiniteUnitCubic

/-- The real specialization of the sextic obstruction is uniformly
positive, including when the cubic center is zero. -/
theorem positive_sextic (x : ℝ) :
    0 < 35*x^6/32-5*x^3/4+1 := by
  have sq := sq_nonneg (7*x^3-4)
  nlinarith

variable {F : Type*} [Field F] [CharZero F]

/-- Clearing the unit h from the square and sigma equations removes s. -/
theorem centered_square (h n s q t g w ν : F)
    (hs : 2*n+3*h*s+2*g*t=0)
    (hw : 12*h*q^2 = -24*w-8*ν*t^2+12*n*s+9*h*s^2) :
    3*h^2*q^2 + 6*h*w+n^2 = (g^2-2*ν*h)*t^2 := by
  linear_combination (h/4)*hw+((2*n+3*h*s-2*g*t)/4)*hs

/-- Local count of the simple cubic component after the two base factors
of the resultant have been removed. -/
theorem cubic_component_count : 52-2*6=40 ∧ 3*(52-2*6)=120 := by decide

#print axioms positive_sextic
#print axioms centered_square
#print axioms cubic_component_count
end MF25.TiltedFiniteUnitCubic
