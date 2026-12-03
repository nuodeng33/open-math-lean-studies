import Mathlib.Tactic

namespace MF25.TiltedFiniteLargeQ
variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
/-- At a finite cubic angular point with unequal displacements, E and
the eleventh row solve for the symmetric sum unless a real-positive
quadratic obstruction is present. -/
theorem mixed_sum_coefficient (u v : F) (g : 12*u^2+36*u+16*v-5=0) :
    12*u^2-84*u-16*v+39=24*u^2-48*u+34 := by
  linear_combination -g

theorem sum_obstruction_pos (u : ℝ) : 0 < 24*u^2-48*u+34 := by
  nlinarith [sq_nonneg (u-1)]

omit [CharZero F] in
/-- The seventh and tilted ninth rows are independent on all odd-residue
heads, even when the former seventh-row pivot B vanishes. -/
theorem solve_beam (a b ν x y p r : F) (h0 : y-ν*x=p) (h1 : b*x+a*y=r) :
    (b+ν*a)*x=r-a*p ∧ (b+ν*a)*y=b*p+ν*r := by
  constructor
  · linear_combination h1-a*h0
  · linear_combination b*h0+ν*h1

/-- In the final large-quadratic window the fifth row contradicts the
nonzero normalized ninth and seventh requirements. -/
theorem no_large_quadratic (l ν beam ninth tenth : F) (hl : l≠0) (hv : ν≠0)
    (h7 : -(beam*tenth)=5*l) (h9 : ninth=ν*tenth) (h5 : 2*ninth=0) : False := by
  have hn : ninth=0 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
  have ht : tenth=0 := (mul_eq_zero.mp (h9.symm.trans hn)).resolve_left hv
  rw [ht] at h7
  apply hl
  linear_combination (-1/5 : F)*h7

#print axioms mixed_sum_coefficient
#print axioms sum_obstruction_pos
#print axioms solve_beam
#print axioms no_large_quadratic
end MF25.TiltedFiniteLargeQ
