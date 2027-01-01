import TwinCurveBranch

namespace TwinCurve

variable {R : Type*} [Ring R]

theorem invert {X H I : R} (h : Good X H) (hi : X*I=1) (hl : I*X=1) :
    Good I (H*I^2) := by
  have hc := inverse_comm h hi hl
  constructor
  · exact hc.mul_right ((Commute.refl I).pow_right 2)
  · rw [(hc.symm.pow_right 2).mul_pow,h.sq,← pow_mul]
    exact inv_cube hi

end TwinCurve
