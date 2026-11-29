import MatrixCertificates.NodalIntegral
import MatrixCertificates.Patches
import MatrixFormal.Bridge

namespace MatrixCertificates

/-- For every real q in the entire interval, the four-node Lagrange integration
matrix admits a positive diagonal whose stiff iteration matrix has fourth power
zero. The endpoint q=5/12 is shared by the two closed certificate patches. -/
theorem geometric_four_stage (q : ℝ) (hlo : 1/3 ≤ q) (hhi : q ≤ 1/2) :
    ∃ d : Fin 4 → ℝ, (∀ i, 0 < d i) ∧
      (1 - (Matrix.diagonal d)⁻¹ * nodalIntegral q)^4 = 0 := by
  have hq : 0 < q := by linarith
  have h1 : q < 1 := by linarith
  obtain ⟨z, hz, heq⟩ := geometric_equation_exists q hlo hhi
  let d : Fin 4 → ℝ := fun i => node q i * z i
  have hd (i : Fin 4) : 0 < d i := mul_pos (pow_pos hq _) (hz i)
  have hw : IsUnit (primitiveValues q).det := by
    rw [primitive_det, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hq.ne') (separation_pos hq h1).ne'
  have hdunit : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hd i).ne')
  refine ⟨d, hd, ?_⟩
  rw [nodalIntegral_eq hq h1]
  exact MatrixFormal.collocation_pow_four_of_pencil _ _ _ hw (derivative_det_unit hq h1)
    hdunit (pencil_of_equations q z heq)

/-- The same existence assertion with the actual Lagrange integrals computed
from the ascending list of nodes q³,q²,q,1. -/
theorem geometric_four_stage_ascending (q : ℝ) (hlo : 1/3 ≤ q) (hhi : q ≤ 1/2) :
    ∃ d : Fin 4 → ℝ, (∀ i, 0 < d i) ∧
      (1 - (Matrix.diagonal d)⁻¹ * ascendingNodalIntegral q)^4 = 0 := by
  obtain ⟨d, hd, h⟩ := geometric_four_stage q hlo hhi
  let e : Equiv.Perm (Fin 4) := Fin.revPerm
  refine ⟨d ∘ e.symm, fun i => hd (e.symm i), ?_⟩
  have hdiag : Matrix.reindex e e (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) :=
    Matrix.submatrix_diagonal_equiv d e.symm
  have hp := congrArg (Matrix.reindexAlgEquiv ℝ ℝ e) h
  rw [ascendingNodalIntegral_eq_reindex]
  change (1 - (Matrix.diagonal (d ∘ e.symm))⁻¹ * Matrix.reindex e e (nodalIntegral q)) ^ 4 = 0
  simpa only [map_pow, map_sub, map_mul, map_one, map_zero, Matrix.reindexAlgEquiv_apply,
    ← Matrix.inv_reindex, hdiag] using hp

end MatrixCertificates

#print axioms MatrixCertificates.geometric_four_stage
#print axioms MatrixCertificates.geometric_four_stage_ascending
