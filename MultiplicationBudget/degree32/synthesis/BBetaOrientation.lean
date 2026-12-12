import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MF25.BBetaOrientation

variable {K : Type*} [Field K]

theorem escape_det (z p q r : K) (hz : z ≠ 0) :
    Matrix.det !![-1/z^2, 0, 0, 0;
                  p, z, 0, 0;
                  q, 0, z, 0;
                  r, 0, 0, z] = -z := by
  rw [Matrix.det_of_lowerTriangular, Fin.prod_univ_four]
  · change -1/z^2*z*z*z = -z
    field_simp
  · intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem constant_det (z p q r w : K) (hz : z ≠ 0) :
    Matrix.det !![-1/z^2, 0, 0, 0, 0;
                  p, z, 0, 0, 0;
                  q, 0, z, 0, 0;
                  r, 0, 0, z, 0;
                  w, 0, 0, 0, z] = -z^2 := by
  rw [Matrix.det_of_lowerTriangular, Fin.prod_univ_five]
  · change -1/z^2*z*z*z*z = -z^2
    field_simp
  · intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Equal orientation in the escape charts implies opposite raw orientations
when the two chart parameters have opposite signs. -/
theorem opposite_raw {z₁ z₂ J₁ J₂ raw₁ raw₂ : ℝ}
    (h₁ : J₁ = (-z₁)*raw₁) (h₂ : J₂ = (-z₂)*raw₂)
    (hj : 0 < J₁*J₂) (hz : z₁*z₂ < 0) : raw₁*raw₂ < 0 := by
  have he : J₁*J₂ = (z₁*z₂)*(raw₁*raw₂) := by rw [h₁, h₂]; ring
  rw [he] at hj
  exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hz.le h)) hj

#print axioms escape_det
#print axioms constant_det
#print axioms opposite_raw

end MF25.BBetaOrientation
