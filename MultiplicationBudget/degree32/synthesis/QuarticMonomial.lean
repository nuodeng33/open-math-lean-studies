import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarticMonomial
variable {K : Type*} [Field K] [CharZero K]

/-- The z³ mixed row is the octic constant times the original t pivot. -/
theorem constant_vanishes (c x y sig : K)
    (hs : sig = -(1+30*x)/4+2*y) (hu : sig ≠ 0)
    (hr : c*(1/2+15*x-4*y)=0) : c=0 := by
  have v : c*sig=0 := by linear_combination c*hs-hr/2
  exact (mul_eq_zero.mp v).resolve_right hu

/-- Factoring the low mixed row recovers the two original divisor slots. -/
theorem low_slots (a b u v c : K) :
    (4*a+(c-5/3)*u)*(4*b+(c-5/3)*v) =
      16*(a*b)+4*(c-5/3)*(a*v+b*u)+(c-5/3)^2*(u*v) := by ring

/-- For a dimensionless slope satisfying the low row, one of the two
    specific slopes equals 5/12. -/
theorem possible_axes (r t : K) (hr : (4*r-5/3)*(4*t-5/3)=0) :
    r=5/12 ∨ t=5/12 := by
  rcases mul_eq_zero.mp hr with h|h
  · left; linear_combination h/4
  · right; linear_combination h/4

#print axioms constant_vanishes
#print axioms low_slots
#print axioms possible_axes
end MF25.QuarticMonomial
