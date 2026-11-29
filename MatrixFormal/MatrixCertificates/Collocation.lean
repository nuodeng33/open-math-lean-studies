import MatrixCertificates.DataModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Moment characterization of the geometric-node collocation matrix, and exact
  coefficient identity connecting the certificate residuals to its pencil. -/
namespace MatrixCertificates

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Descending order of the four nodes. Changing node order permutes rows and
columns of the integration matrix simultaneously. -/
def node (q : ℝ) (i : Fin 4) : ℝ := q ^ (i : ℕ)

/-- Nodal values of t, t², t³, t⁴. -/
def primitiveValues (q : ℝ) : M4 := fun i j => node q i ^ (j.val + 1)

/-- Nodal values of the derivatives of t, t², t³, t⁴. -/
def derivativeValues (q : ℝ) : M4 :=
  fun i j => ((j : ℝ) + 1) * node q i ^ (j : ℕ)

/-- The matrix sends values of each derivative to the values of its zero-based
primitive. These derivatives form a basis of the cubic polynomials. -/
noncomputable def collocation (q : ℝ) : M4 := primitiveValues q * (derivativeValues q)⁻¹

def positiveDiagonal (q : ℝ) (z : State) : M4 :=
  Matrix.diagonal fun i => node q i * z i

private theorem det4 (A : M4) : A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1 : ℝ)^0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1 : ℝ)^1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1 : ℝ)^2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1 : ℝ)^3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) = _
  ring

/-- Factor shared by the two nodal determinants, with the powers of q removed. -/
def separationFactor (q : ℝ) : ℝ :=
  (q - 1)^6 * (q + 1)^2 * (q^2 + q + 1)

theorem primitive_det (q : ℝ) :
    (primitiveValues q).det = q^10 * separationFactor q := by
  rw [det4]
  norm_num [primitiveValues, node, separationFactor]
  ring

theorem derivative_det (q : ℝ) :
    (derivativeValues q).det = 24 * q^4 * separationFactor q := by
  rw [det4]
  norm_num [derivativeValues, node, separationFactor]
  ring

theorem separation_pos {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    0 < separationFactor q := by
  have h : q - 1 ≠ 0 := by linarith
  unfold separationFactor
  positivity

theorem derivative_det_unit {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    IsUnit (derivativeValues q).det := by
  rw [derivative_det, isUnit_iff_ne_zero]
  have := separation_pos hq h1
  positivity

/-- Polynomial exactness and uniqueness characterize the standard integration
matrix on four distinct nodes. -/
theorem moments {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    collocation q * derivativeValues q = primitiveValues q := by
  unfold collocation
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (derivative_det_unit hq h1), Matrix.mul_one]

theorem unique_of_moments {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    {A : M4} (h : A * derivativeValues q = primitiveValues q) :
    A = collocation q := by
  unfold collocation
  rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (derivative_det_unit hq h1),
    Matrix.mul_one]

set_option maxHeartbeats 6000000 in
theorem residual_identity (q x : ℝ) (z : State) :
    (x • primitiveValues q - positiveDiagonal q z * derivativeValues q).det -
      (primitiveValues q).det * (x-1)^4 =
      q^10 * (-equation0 q z * x^3 + equation1 q z * x^2 -
        equation2 q z * x + equation3 q z) := by
  rw [det4, primitive_det]
  simp only [positiveDiagonal, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_mul]
  norm_num [primitiveValues, derivativeValues, node, equation0, equation1, equation2,
    equation3, separationFactor]
  ring

theorem pencil_of_equations (q : ℝ) (z : State) (h : ∀ i, equation q z i = 0) (x : ℝ) :
    (x • primitiveValues q - positiveDiagonal q z * derivativeValues q).det =
      (primitiveValues q).det * (x-1)^4 := by
  have h0 : equation0 q z = 0 := h 0
  have h1 : equation1 q z = 0 := h 1
  have h2 : equation2 q z = 0 := h 2
  have h3 : equation3 q z = 0 := h 3
  simpa only [h0, h1, h2, h3, neg_zero, zero_mul, add_zero, sub_zero, mul_zero,
    sub_eq_zero] using residual_identity q x z

end MatrixCertificates
