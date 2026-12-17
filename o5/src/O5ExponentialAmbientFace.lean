module

public import O5ExponentialMode
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-! Embed each symmetric operator on its tied physical gate subspace
into one ambient Euclidean space. This is needed for applying the
finite-face normalized mode theorem to a path with switching faces. -/
open InnerProductSpace
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ambientFaceOperator (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : S →L[ℝ] S) : E →L[ℝ] E := S.subtypeL.comp (A.comp S.orthogonalProjectionOnto)

theorem ambientFaceOperator_apply_subtype (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : S →L[ℝ] S) (x : S) : ambientFaceOperator S A x = (A x : E) := by
  have h := S.orthogonalProjectionOnto_mem_subspace_eq_self x
  change (A (S.orthogonalProjectionOnto x) : E) = (A x : E)
  rw [h]

theorem ambientFaceOperator_symmetric (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : S →L[ℝ] S) (hA : A.toLinearMap.IsSymmetric) :
    (ambientFaceOperator S A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ ((A (S.orthogonalProjectionOnto x) : S) : E) y =
    inner ℝ x ((A (S.orthogonalProjectionOnto y) : S) : E)
  calc
    _ = inner ℝ (A (S.orthogonalProjectionOnto x)) (S.orthogonalProjectionOnto y) :=
      (S.inner_orthogonalProjectionOnto_eq_of_mem_left (A (S.orthogonalProjectionOnto x)) y).symm
    _ = inner ℝ (S.orthogonalProjectionOnto x) (A (S.orthogonalProjectionOnto y)) := hA _ _
    _ = _ := S.inner_orthogonalProjectionOnto_eq_of_mem_right (A (S.orthogonalProjectionOnto y)) x

theorem ambientFaceOperator_ray_subtype (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : S →L[ℝ] S) (x : S) : ray (ambientFaceOperator S A) x = ray A x := by
  change inner ℝ (ambientFaceOperator S A (x : E)) (x : E) = inner ℝ (A x) x
  rw [ambientFaceOperator_apply_subtype]
  exact (S.coe_inner (A x) x).symm

#print axioms ambientFaceOperator_symmetric
end
end MAIS.O5ExponentialAngular
