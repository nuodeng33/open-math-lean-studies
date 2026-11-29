import MatrixCertificates.FullFourReduction
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MatrixCertificates.FullFour

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def minor2 (M : Mat) (i j : Fin 4) :=
  M i i * M j j - M i j * M j i

def minor3 (M : Mat) (i j k a b c : Fin 4) :=
  M i a * M j b * M k c - M i a * M j c * M k b -
  M i b * M j a * M k c + M i b * M j c * M k a +
  M i c * M j a * M k b - M i c * M j b * M k a

def principal (M : Mat) : Coeffs :=
  ⟨M 0 0, M 1 1, M 2 2, M 3 3,
    minor2 M 0 1, minor2 M 0 2, minor2 M 0 3,
    minor2 M 1 2, minor2 M 1 3, minor2 M 2 3,
    minor3 M 0 1 2 0 1 2, minor3 M 0 1 3 0 1 3,
    minor3 M 0 2 3 0 2 3, minor3 M 1 2 3 1 2 3⟩

private theorem expand4 (M : Mat) : M.det =
   1 * M 0 0 * minor3 M 1 2 3 1 2 3 +
   (-1) * M 0 1 * minor3 M 1 2 3 0 2 3 +
   1 * M 0 2 * minor3 M 1 2 3 0 1 3 +
   (-1) * M 0 3 * minor3 M 1 2 3 0 1 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change ((-1 : ℝ)^0) * M 0 0 * minor3 M 1 2 3 1 2 3 +
   ((-1 : ℝ)^1) * M 0 1 * minor3 M 1 2 3 0 2 3 +
   ((-1 : ℝ)^2) * M 0 2 * minor3 M 1 2 3 0 1 3 +
   ((-1 : ℝ)^3) * M 0 3 * minor3 M 1 2 3 0 1 2 = _
  ring

def poly (p : Coeffs) (detB t x y z w : ℝ) :=
  t^4 - (p.a*x + p.b*y + p.c*z + p.d*w)*t^3 +
  (p.ab*x*y + p.ac*x*z + p.ad*x*w + p.bc*y*z + p.bd*y*w + p.cd*z*w)*t^2 -
  (p.abc*x*y*z + p.abd*x*y*w + p.acd*x*z*w + p.bcd*y*z*w)*t + detB*x*y*z*w

def scaling (x y z w : ℝ) : Mat := Matrix.diagonal ![x,y,z,w]

private theorem vec2 (x y z w : ℝ) : ![x,y,z,w] 2 = z := rfl
private theorem vec3 (x y z w : ℝ) : ![x,y,z,w] 3 = w := rfl

set_option maxHeartbeats 4000000 in
theorem pencil_expansion (M : Mat) (t x y z w : ℝ) :
    (t • (1 : Mat) - M * scaling x y z w).det = poly (principal M) M.det t x y z w := by
  rw [expand4, expand4 M]
  have f01 : (0 : Fin 4) ≠ 1 := by decide
  have f02 : (0 : Fin 4) ≠ 2 := by decide
  have f03 : (0 : Fin 4) ≠ 3 := by decide
  have f10 : (1 : Fin 4) ≠ 0 := by decide
  have f12 : (1 : Fin 4) ≠ 2 := by decide
  have f13 : (1 : Fin 4) ≠ 3 := by decide
  have f20 : (2 : Fin 4) ≠ 0 := by decide
  have f21 : (2 : Fin 4) ≠ 1 := by decide
  have f23 : (2 : Fin 4) ≠ 3 := by decide
  have f30 : (3 : Fin 4) ≠ 0 := by decide
  have f31 : (3 : Fin 4) ≠ 1 := by decide
  have f32 : (3 : Fin 4) ≠ 2 := by decide
  norm_num [poly, principal, scaling, minor2, minor3, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.one_apply, vec2, vec3,
    f01, f02, f03, f10, f12, f13, f20, f21, f23, f30, f31, f32] <;> ring

theorem system_iff_pencil (M : Mat) (hm : M.det = 24) (x y z w : ℝ) :
    system (principal M) x y z w ↔
    ∀ t : ℝ, (t • (1 : Mat) - M * scaling x y z w).det = (t-1)^4 := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩ t
    rw [pencil_expansion, hm, poly, h1, h2, h3, h4]
    ring
  · intro h
    have polys (t : ℝ) : poly (principal M) 24 t x y z w = (t-1)^4 := by
      simpa only [pencil_expansion, hm] using h t
    have h0 := polys 0
    have h1 := polys 1
    have h2 := polys 2
    have h3 := polys 3
    unfold poly at h0 h1 h2 h3
    unfold system
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3]

/-- Exact two-variable characterization for the actual matrix pencil, with
the same nonsingular pivot condition as in the chart theorem. -/
theorem pencil_exists_iff_two_equations (M : Mat) (hm : M.det = 24) (y z : ℝ)
    (hy : 0 < y) (hz : 0 < z) (hδ : pivot (principal M) ≠ 0) :
    (∃ x w : ℝ, 0 < x ∧ 0 < w ∧ ∀ t : ℝ,
      (t • (1 : Mat) - M * scaling x y z w).det = (t-1)^4) ↔
    0 < leftNum (principal M) y z / pivot (principal M) ∧
    0 < rightNum (principal M) y z / pivot (principal M) ∧ twoEquations (principal M) y z := by
  simpa only [system_iff_pencil M hm] using positive_system_iff (principal M) y z hy hz hδ

noncomputable section

def normalized (c : Fin 4 → ℝ) : Mat :=
  Matrix.vandermonde c * scaling 1 2 3 4 * (Matrix.vandermonde c)⁻¹

theorem normalized_det (c : Fin 4 → ℝ) (hc : Function.Injective c) :
    (normalized c).det = 24 := by
  have hn : (Matrix.vandermonde c).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hc
  rw [normalized, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
  have hs : (scaling 1 2 3 4).det = 24 := by
    norm_num [scaling, Matrix.det_diagonal, Fin.prod_univ_four, vec2, vec3]
  rw [hs, Ring.inverse_eq_inv]
  field_simp

/-- Apply the Cramer chart directly to the Vandermonde normalization of the
four-node collocation pencil. Distinctness is the only condition needed for
the determinant normalization. -/
theorem nodal_pencil_iff_two_equations
    (c : Fin 4 → ℝ) (hc : Function.Injective c) (y z : ℝ)
    (hy : 0 < y) (hz : 0 < z) (hδ : pivot (principal (normalized c)) ≠ 0) :
    (∃ x w : ℝ, 0 < x ∧ 0 < w ∧ ∀ t : ℝ,
      (t • (1 : Mat) - normalized c * scaling x y z w).det = (t-1)^4) ↔
    0 < leftNum (principal (normalized c)) y z / pivot (principal (normalized c)) ∧
    0 < rightNum (principal (normalized c)) y z / pivot (principal (normalized c)) ∧
    twoEquations (principal (normalized c)) y z :=
  pencil_exists_iff_two_equations _ (normalized_det c hc) _ _ hy hz hδ

end
end MatrixCertificates.FullFour
