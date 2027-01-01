import LegendreGridProduct
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace LegendreGrid
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem floor_det {Q : Matrix I I ℝ} (h : Q.PosSemidef) {u : ℝ} (hu : 0 ≤ u) :
    u ^ Fintype.card I ≤ (Q + u • (1 : Matrix I I ℝ)).det := by
  let U := h.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  let d : I → ℝ := h.1.eigenvalues
  have he : Q + u • (1 : Matrix I I ℝ) = φ (diagonal (fun i => d i + u)) := by
    have hi : diagonal (fun i => d i + u) = diagonal d + u • (1 : Matrix I I ℝ) := by
      ext i j
      simp only [diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split <;> simp
    rw [hi, map_add, map_smul, map_one]
    congr 1
    simpa [d, φ, U] using h.1.spectral_theorem
  have hd : ∀ A, (φ A).det = A.det := by
    intro A
    change ((U : Matrix I I ℝ) * A * star (U : Matrix I I ℝ)).det = _
    have hh := congrArg Matrix.det U.property.2
    rw [det_mul, det_one] at hh
    rw [det_mul, det_mul, mul_comm (U : Matrix I I ℝ).det, mul_assoc, hh, mul_one]
  rw [he, hd, det_diagonal]
  calc
    u ^ Fintype.card I = ∏ _ : I, u := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hu) (fun i _ => le_add_of_nonneg_left (h.eigenvalues_nonneg i))

end LegendreGrid
