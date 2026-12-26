import QuadraticJacobian
namespace MF01.General
open MvPolynomial
noncomputable section
def affineQuadrics (A B Cc : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : Q :=
  quadrics A B Cc i + C (L i 0)*X 0+C (L i 1)*X 1+C (L i 2)*X 2+C (v i)

def affineJac (A B Cc : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) Q :=
  fun i j => pderiv j (affineQuadrics A B Cc L v i)

def affineRows (A B Cc : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) Q :=
  fun i j => jacRows A B Cc i j + C (L i j)

lemma affineJac_eq (A B Cc : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    affineJac A B Cc L v = affineRows A B Cc L := by
  apply Matrix.ext
  intro i j
  unfold affineRows
  rw [← jac_eq]
  fin_cases j <;> simp [affineJac,affineQuadrics,jac,pderiv_X] 

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- All fixed lower-degree coordinates change the quadratic slice only by
affine perturbations. Its mixed cubic determinant derivative remains -16. -/
theorem mixed_det (A B Cc : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3→ℝ) :
    pderiv 2 (pderiv 1 (pderiv 0 (affineJac A B Cc L v).det)) = C (-16) := by
  rw [affineJac_eq, Matrix.det_fin_three]
  have h2 : (C (2:ℝ):Q) = 2 := C_eq_natCast 2
  have h16 : (C (16:ℝ):Q) = 16 := C_eq_natCast 16
  simp [affineRows,jacRows,pderiv_X]
  simp only [h2,h16]
  ring

#print axioms mixed_det
end
end MF01.General
