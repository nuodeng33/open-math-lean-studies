module

public import EulerPhysical
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! The right-node determinant identity is valid for singular top-left
blocks. The nonsingular Schur complement is extended by exact equality
of polynomials, not a division at the potentially zero target. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_border_one_nonsingular (A : Matrix ι ι ℝ) (B : Matrix ι Unit ℝ)
    (C' : Matrix Unit ι ℝ) (hA : A.det ≠ 0) :
    (fromBlocks A B C' (0 : Matrix Unit Unit ℝ)).det =
      -(C' * A.adjugate * B) () () := by
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  letI := Matrix.invertibleOfIsUnitDet A hA'
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.nonsing_inv_apply A hA',
    Matrix.mul_smul,Matrix.smul_mul,zero_sub,Matrix.det_eq_elem_of_subsingleton _ ()]
  simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  have hU : (((hA'.unit⁻¹ : ℝˣ) : ℝ)) = (A.det)⁻¹ := by
    rw [Units.val_inv_eq_inv_val,IsUnit.unit_spec]
  rw [hU]
  field_simp

theorem det_border_one (A : Matrix ι ι ℝ) (B : Matrix ι Unit ℝ)
    (C' : Matrix Unit ι ℝ) :
    (fromBlocks A B C' (0 : Matrix Unit Unit ℝ)).det =
      -(C' * A.adjugate * B) () () := by
  let M : Matrix ι ι ℝ[X] := charmatrix (-A)
  let B' := B.map Polynomial.C
  let D' := C'.map Polynomial.C
  let P : ℝ[X] := (fromBlocks M B' D' (0 : Matrix Unit Unit ℝ[X])).det
  let Q : ℝ[X] := -(D'*M.adjugate*B') () ()
  have Aeval (t : ℝ) : M.map (evalRingHom t) = algebraMap ℝ (Matrix ι ι ℝ) t + A := by
    ext i j : 1
    by_cases h : i = j <;>
      simp [M,Matrix.charmatrix,Matrix.map_apply,Matrix.algebraMap_matrix_apply,h]
  have Peval (t : ℝ) : P.eval t =
      (fromBlocks (algebraMap ℝ (Matrix ι ι ℝ) t + A) B C' (0 : Matrix Unit Unit ℝ)).det := by
    change (evalRingHom t) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [RingHom.mapMatrix_apply,Matrix.map_apply,B',D',← Aeval t,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
  have Qeval (t : ℝ) : Q.eval t =
      -(C'*(algebraMap ℝ (Matrix ι ι ℝ) t + A).adjugate*B) () () := by
    let F := evalRingHom t
    change F (-((D' * M.adjugate * B') () ())) = _
    rw [map_neg]
    change -((F.mapMatrix (D'*M.adjugate*B')) () ()) = _
    have h₁ : D'.map F = C' := by ext i j; simp [D',F,Matrix.map_apply]
    have h₂ : B'.map F = B := by ext i j; simp [B',F,Matrix.map_apply]
    have h₃ : M.adjugate.map F = (M.map F).adjugate := F.map_adjugate M
    change -(((D' * M.adjugate * B').map F) () ()) = _
    rw [Matrix.map_mul,Matrix.map_mul,h₁,h₂,h₃,Aeval]
  have hDet (t : ℝ) : (-A).charpoly.eval t = (algebraMap ℝ (Matrix ι ι ℝ) t + A).det := by
    rw [Matrix.eval_charpoly,sub_neg_eq_add]
    rfl
  have heq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.diff (Polynomial.finite_setOf_isRoot (Matrix.charpoly_monic (-A)).ne_zero)).mono
    intro t ht
    have hs : (-A).charpoly.eval t ≠ 0 := ht.2
    change P.eval t = Q.eval t
    rw [Peval,Qeval]
    exact det_border_one_nonsingular _ B C' (by rwa [← hDet])
  have H := congrArg (fun a : ℝ[X] => a.eval 0) heq
  simpa only [Peval,Qeval,map_zero,zero_add] using H

#print axioms IE28.det_border_one

end
end IE28
