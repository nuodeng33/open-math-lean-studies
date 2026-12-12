import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Field.Basic

namespace MF25.AHighOrder

theorem linear_even {k n r : ℤ} (hk : k + 8*n + r = 17*n) (hr : r = 3*n) :
    Even k := by
  exact ⟨3*n, by omega⟩

/-- The equality holds for arbitrary m, in particular for m = 2*n. -/
theorem quadratic_even {k m R : ℤ} (hk : k + 4*m + R = 8*m) (hr : R = 0) :
    Even k := by
  exact ⟨2*m, by omega⟩

/-- The critical shift contributes an even term for every integer s. -/
theorem critical_even {k m s : ℤ} (hk : k + 4*m + 2*s = 8*m) :
    Even k := by
  exact ⟨2*m - s, by omega⟩

theorem quartic_shift_even {k m l e q2 : ℤ} (hk : k + 4*m = l + e)
    (hl : 2*l + q2 = 17*m) (he : q2 + 2*e = m) : Even k := by
  exact ⟨2*m + e, by omega⟩

variable {K : Type*} [Field K]

theorem root_split {i U : K} (hi : i^2 = -1) (hu : (5*U - 2)^2 = -1) :
    5*U - 2 = i ∨ 5*U - 2 = -i :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hi.symm)

theorem exclude_nonsquare {U : K} (hn : ¬ IsSquare (-1 : K)) :
    (5*U - 2)^2 ≠ -1 := by
  intro hu
  exact hn ⟨5*U - 2, hu.symm.trans (pow_two _)⟩

#print axioms linear_even
#print axioms quadratic_even
#print axioms critical_even
#print axioms quartic_shift_even
#print axioms root_split
#print axioms exclude_nonsquare

end MF25.AHighOrder
