import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MF25.AReciprocalG

/-- The two remainder equations recover the original zero locus in both directions. -/
theorem recover {k : Type*} [Field k] {s A B r C F Y u v : k}
    (ha : A ≠ 0) (hc : C = r + u*F) (hs : A*s + B = F - v*r) :
    F = 0 ∧ C = 0 ∧ Y = 0 ↔ s = -B/A ∧ r = 0 ∧ Y = 0 := by
  constructor
  · rintro ⟨hf, hC, hy⟩
    have hr : r = 0 := by simpa [hf, hC] using hc.symm
    rw [hf, hr, mul_zero, sub_zero] at hs
    exact ⟨(eq_div_iff ha).mpr ((mul_comm s A).trans (eq_neg_of_add_eq_zero_left hs)), hr, hy⟩
  · rintro ⟨hs', hr, hy⟩
    have hm := (eq_div_iff ha).mp hs'
    rw [mul_comm A s, hm, neg_add_cancel, hr, mul_zero, sub_zero] at hs
    exact ⟨hs.symm, by simp [hc, hr, ← hs], hy⟩

/-- The second shear uses the already updated first row. -/
theorem determinant_shears {R : Type*} [CommRing R] (a b c d e f g h i u v : R) :
    Matrix.det !![a-u*d, b-u*e, c-u*f;
                  d-v*(a-u*d), e-v*(b-u*e), f-v*(c-u*f);
                  g, h, i] =
    Matrix.det !![a, b, c; d, e, f; g, h, i] := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

/-- Only the denominator factors need to be nonzero. -/
theorem sign_conversion {x y K T J : ℝ} (hx : x ≠ 0) (hk : K ≠ 0)
    (hj : J = -4*x*T*y) : 0 < J/(-K^12*x) ↔ 0 < T*y := by
  have hp : 0 < K^12 := by
    rw [show 12 = 6*2 by decide, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 6 hk)
  have he : J/(-K^12*x) = 4*(T*y)/K^12 := by
    rw [hj]
    field_simp
  rw [he, div_pos_iff_of_pos_right hp, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)]

#print axioms recover
#print axioms determinant_shears
#print axioms sign_conversion

end MF25.AReciprocalG
