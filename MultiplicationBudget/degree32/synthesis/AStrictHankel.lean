import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.AStrictHankel

/-- Only E and y need to be cancelled. -/
theorem recover {C y z E : ℝ} (hy : y ≠ 0) (he : E ≠ 0)
    (h₁ : 5*E + C*z^2 = 0) (h₂ : -10*E - 3*E*z*y - C*z^2/2 = 0) :
    z = -5/(2*y) ∧ E = -5*C/(4*y^2) := by
  have hz : z = -5/(2*y) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hy)).mpr
    apply mul_left_cancel₀ he
    linear_combination -(h₁ + 2*h₂)/3
  refine ⟨hz, ?_⟩
  rw [hz] at h₁
  linear_combination h₁/5

/-- The third row in the second determinant is shifted by y times the
third row of the first determinant. No division by C is required. -/
theorem hankel_minors {y m2 m3 m4 m5 b C D P Q : ℝ}
    (hc : C = m2-y^2) (hd : D = m3-y*m2) (hb : C*b+D = 0)
    (hp : P = m4-m2^2 + b*D)
    (hq : Q = m5-m2*m3 + b*(m4-y*m3) - y*P) :
    C*P = Matrix.det !![1,y,m2; y,m2,m3; m2,m3,m4] ∧
    C*Q = Matrix.det !![1,y,m2; y,m2,m3; m3-y*m2,m4-y*m3,m5-y*m4] := by
  subst Q P D C
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  constructor
  · linear_combination (m3-y*m2)*hb
  · linear_combination (m4-y*m3-y*(m3-y*m2))*hb

theorem count : (23768 : ℕ) + 2*(11+13) = 23816 := by norm_num

#print axioms recover
#print axioms hankel_minors
#print axioms count

end MF25.AStrictHankel
