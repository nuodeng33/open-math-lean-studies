import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarticNonicLift
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The original S-coordinate is recovered without a quadratic choice. -/
theorem signed_recovery (u S : K) (h : S ≠ 0) :
    (u*S^3)^2/(-S/2)^5 = -32*u^2*S := by field_simp; ring

/-- The sixth-slot polynomial determines the divisor constant on this chart. -/
theorem divisor_constant (r b : K) (h : 1-6*r+4*b+3*r^2 = 0) :
    b=(-1+6*r-3*r^2)/4 := by linear_combination h/4

omit [CharZero K] in
/-- Normalize the projective entries by the independent target head. -/
theorem kernel_scale (B l Y : K) (h : 3*B+2*l ≠ 0) :
    3*(B*(Y/(3*B+2*l)))+2*(l*(Y/(3*B+2*l)))=Y := by field_simp

#print axioms signed_recovery
#print axioms divisor_constant
#print axioms kernel_scale
end MF25.QuarticNonicLift
