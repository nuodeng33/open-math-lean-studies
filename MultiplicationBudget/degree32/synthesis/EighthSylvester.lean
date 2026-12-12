import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace MF25.EighthSylvester

open Matrix

def col : Fin 8 → ℕ := ![3, 2, 1, 0, 0, 0, 0, 0]
def row : Fin 8 → ℕ := ![1, 1, 0, 0, 0, 0, 0, 0]

variable {R : Type*} [CommRing R] {S S' : Matrix (Fin 8) (Fin 8) R} {δ : R}

/-- Take determinants before any cancellation. The column weights sum to six
and the row weights to two. -/
theorem scaled_det (h : ∀ i j, S' i j * δ ^ col j = δ ^ row i * S i j) :
    S'.det * δ^6 = δ^2 * S.det := by
  have hm : S' * diagonal (fun j => δ ^ col j) =
      diagonal (fun i => δ ^ row i) * S := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    exact h i j
  have hc : ∑ j, col j = 6 := by decide
  have hr : ∑ i, row i = 2 := by decide
  have hd := congrArg Matrix.det hm
  rw [det_mul, det_mul, det_diagonal, det_diagonal,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hc, hr] at hd
  exact hd

/-- A nonzero scale in a ring without zero divisors leaves a fourth power. -/
theorem fourth_power [NoZeroDivisors R] (hδ : δ ≠ 0)
    (h : ∀ i j, S' i j * δ ^ col j = δ ^ row i * S i j) :
    S.det = δ^4 * S'.det := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hδ)
  rw [← scaled_det h, ← mul_assoc, ← pow_add, mul_comm S'.det]

/-- The fourth entry witnesses that the truncated power vector is nonzero. -/
theorem truncated_kernel {F : Type*} [Field F] (S' : Matrix (Fin 8) (Fin 8) F)
    (h : ∃ b : F, b ≠ 0 ∧ S'.mulVec ![0, 0, 0, b^3, b^4, b^5, b^6, b^7] = 0) :
    S'.det = 0 := by
  obtain ⟨b, hb, he⟩ := h
  by_contra hd
  have hi : Function.Injective S'.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hz := hi (he.trans (mulVec_zero S').symm)
  exact pow_ne_zero 3 hb (congrFun hz 3)

#print axioms scaled_det
#print axioms fourth_power
#print axioms truncated_kernel

end MF25.EighthSylvester
