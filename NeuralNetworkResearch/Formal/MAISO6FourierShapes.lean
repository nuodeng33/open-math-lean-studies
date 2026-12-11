import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Doubled Fourier codes and mean planes in O6

These identities apply after subtracting the principal mixed trace. They are
used to compare auxiliary mean planes and pure harmonic variations at width nine.
-/

namespace MAIS.O6FourierShapes

open scoped ComplexConjugate

/-- A bilateral auxiliary's right doubled code is the reflected left code. -/
theorem doubled_right_eq {r t : ℝ} {E : ℂ} (hr : r ≠ 0)
    (hE : E * conj E = 1) :
    (t : ℂ) ^ 2 * E - (t : ℂ) * r =
      -(t : ℂ) * r * E * conj (E - (t : ℂ) / r) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [map_sub, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
  calc
    _ = -(t : ℂ) * r * (1 - E * ((t : ℂ) / r)) := by
      field_simp
      ring
    _ = _ := by rw [← hE]; ring

/-- Determinant of the difference between orthogonal auxiliary and principal mean maps. -/
theorem mean_plane_defect_det (r₁ r₂ q c s : ℝ) (hunit : c ^ 2 + s ^ 2 = 1) :
    Matrix.det !![r₁ * c ^ 2 + r₂ * s ^ 2 - q, (r₁ - r₂) * c * s;
                  (r₁ - r₂) * c * s, r₁ * s ^ 2 + r₂ * c ^ 2 + q] =
      r₁ * r₂ - q ^ 2 + q * (r₁ - r₂) * (c ^ 2 - s ^ 2) := by
  rw [Matrix.det_fin_two_of]
  calc
    _ = r₁ * r₂ * (c ^ 2 + s ^ 2) ^ 2 - q ^ 2 + q * (r₁ - r₂) * (c ^ 2 - s ^ 2) := by
      ring
    _ = _ := by rw [hunit]; ring

/-- The transverse doubled phase tests recover ratio and angle increments. -/
theorem doubled_phase_increments_eq_zero {A B dt dθ : ℝ} (hA : A ≠ 0)
    (hleft : A * dt + B * dθ = 0) (hright : -A * dt + (2 - B) * dθ = 0) :
    dt = 0 ∧ dθ = 0 := by
  have hθ : dθ = 0 := by linarith
  exact ⟨(mul_eq_zero.mp (by simpa [hθ] using hleft)).resolve_left hA, hθ⟩

#print axioms doubled_right_eq
#print axioms mean_plane_defect_det
#print axioms doubled_phase_increments_eq_zero

end MAIS.O6FourierShapes
