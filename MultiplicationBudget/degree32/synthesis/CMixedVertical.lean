import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.CMixedVertical

variable {K : Type*} [Field K]

/-- Subtract two copies of the mixed term before applying the functional. -/
theorem square_readout {R : Type*} [CommRing R] [Algebra K R] (ℓ : R →ₗ[K] K)
    {D L : R} (hs : ℓ ((D+L)^2) = 0) (hm : ℓ ((D+L)*L) = 0) :
    ℓ (D^2) = ℓ (L^2) := by
  have he : D^2 - L^2 = (D+L)^2 - (D+L)*L - (D+L)*L := by ring
  apply sub_eq_zero.mp
  rw [← map_sub, he, map_sub, map_sub, hs, hm, sub_zero, sub_zero]

theorem recover_coordinates [CharZero K] {V A B T Y : K} (hv : V ≠ 0)
    (hp : 12*A*V + 12*B - 3*V*T - 3*Y = 0)
    (hm : 6*A*V - 6*B - 3*V*T/2 + 3*Y/2 = 0) :
    4*A = T ∧ 4*B = Y := by
  constructor
  · apply mul_left_cancel₀ hv
    linear_combination (hp + 2*hm)/6
  · linear_combination (hp - 2*hm)/6

#print axioms square_readout
#print axioms recover_coordinates

end MF25.CMixedVertical
