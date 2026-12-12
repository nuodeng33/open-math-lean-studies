import Mathlib.Tactic.LinearCombination

namespace MF25.ReflectionFifthTie

variable {R : Type*} [Field R] [CharZero R]

/-- The product constraint kills K. The two linear equations make the
quadratic and cubic corrections cancel even before imposing that constraint. -/
theorem fifth_tie {K F L k l : R} (hK : K = F*L) (hKL : K*L = 0)
    (hk : 8*k + 3*K = 0) (hl : 8*l + 3*L = 0) :
    K = 0 ∧ 1-k*F^2+l*F^3 = 1 := by
  constructor
  · rcases mul_eq_zero.mp hKL with hz | hz
    · exact hz
    · rw [hK, hz, mul_zero]
  · linear_combination (F^3*hl - F^2*hk + 3*F^2*hK)/8

theorem fifth_vanishing {Y F : R} (hy : Y = -(16/3)*F)
    (he : 2*F/3 - 3*Y/4 - 2*F/3 = 0) : F = 0 := by
  linear_combination (3*hy + 4*he)/16

#print axioms fifth_tie
#print axioms fifth_vanishing

end MF25.ReflectionFifthTie
