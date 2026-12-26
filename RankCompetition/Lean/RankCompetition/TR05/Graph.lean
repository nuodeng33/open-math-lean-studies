import NLA.TR06.GraphJacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
A single real observable gives the reverse graph estimate. For the collision
application it records the reciprocal of the separation of two summands.
-/

set_option autoImplicit false
noncomputable section
open NLA.TR06
open scoped RealInnerProductSpace ENNReal
namespace RankCompetition.TR05
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]


/-- The square of the graph Jacobian of a scalar observable is exactly one
plus its squared norm, including in dimension zero. -/
theorem scalar_graph_sq (T : E →L[ℝ] ℝ) :
    (graphL2Map T).toLinearMap.normDet ^ 2 = 1 + ‖T‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  let u := fun i => T (b i)
  have hg : Matrix.gram ℝ (fun i => graphL2Map T (b i)) =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit u := by
    ext i j
    rw [Matrix.gram_apply,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
    change ⟪b i,b j⟫ + ⟪T (b i), T (b j)⟫ = _
    rw [b.inner_eq_ite,Real.inner_apply]
    simp [Matrix.replicateCol, Matrix.replicateRow,u]
  have hd : (graphL2Map T).toLinearMap.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => graphL2Map T (b i))).det := by
    simpa using (graphL2Map T).toLinearMap.normDet_sq_eq_det_gram b
  rw [hd,hg,Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  let a := (InnerProductSpace.toDual ℝ E).symm T
  have huu : u ⬝ᵥ u = ∑ i, ⟪b i,a⟫ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, pow_two]
  rw [huu,b.sum_sq_inner_right]
  simp [a]

/-- The scalar formula for an immersion into any finite ambient dimension. -/
theorem augmented_eq (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) (hA : Function.Injective A) :
    (pairedL2Map A B).toLinearMap.normDet =
      (graphL2Map (rangeInverseOperator A B hA)).toLinearMap.normDet *
        A.toLinearMap.normDet := by
  let e := LinearEquiv.ofInjective A.toLinearMap hA
  let T := rangeInverseOperator A B hA
  let j := A.toLinearMap.range.subtypeₗᵢ.withLpProdMap 2 (LinearIsometry.id : ℝ →ₗᵢ[ℝ] ℝ)
  let G := (graphL2Map T).toLinearMap.comp e.toLinearMap
  have hg : (pairedL2Map A B).toLinearMap = j.toLinearMap.comp G := by
    ext v
    have ht : T (e v) = B v := by simp [T,e,rangeInverseOperator]
    change WithLp.toLp 2 (A v, B v) = WithLp.toLp 2 ((e v).val, T (e v))
    rw [ht]
    rfl
  have he : e.toLinearMap.normDet = A.toLinearMap.normDet :=
    LinearMap.normDet_codRestrict (p := A.toLinearMap.range) (f := A.toLinearMap)
      (fun x => LinearMap.mem_range_self _ _)
  rw [hg,LinearMap.normDet_comp,
    show j.toLinearMap.domRestrict G.range =
      (j.comp G.range.subtypeₗᵢ).toLinearMap from rfl,LinearIsometry.normDet_eq_one,one_mul]
  unfold G
  rw [LinearMap.normDet_comp_of_finrank_eq e.toLinearMap _ e.finrank_eq,he]

theorem augmented_le (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) (hA : Function.Injective A) :
    (pairedL2Map A B).toLinearMap.normDet ≤
      (1 + ‖rangeInverseOperator A B hA‖) * A.toLinearMap.normDet := by
  rw [augmented_eq A B hA]
  refine mul_le_mul_of_nonneg_right ?_ A.toLinearMap.normDet_nonneg
  apply (sq_le_sq₀ (LinearMap.normDet_nonneg _) (by positivity)).mp
  rw [scalar_graph_sq]
  nlinarith [norm_nonneg (rangeInverseOperator A B hA)]

/-- A one-coordinate Jacobian bound without a lower bound on the speed
of the original immersion in the escaping direction. -/
theorem augmented_reverse (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) (hA : Function.Injective A)
    (u : E) (hu : B u = 1) {M K : ℝ} (hM : ‖A u‖ ≤ M) (hk : 0 ≤ K)
    (h : ∀ x, ‖B x‖ ≤ K * ‖A x‖) :
    (pairedL2Map A B).toLinearMap.normDet ≤
      (M+1) * K * A.toLinearMap.normDet := by
  have ht : ‖rangeInverseOperator A B hA‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hk
    rintro ⟨_,x,rfl⟩
    change ‖rangeInverseOperator A B hA ((LinearEquiv.ofInjective A.toLinearMap hA) x)‖ ≤
      K * ‖A x‖
    simpa [rangeInverseOperator] using h x
  have h₁ := (h u).trans (mul_le_mul_of_nonneg_left hM hk)
  rw [hu,norm_one] at h₁
  exact (augmented_le A B hA).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) A.toLinearMap.normDet_nonneg)

end RankCompetition.TR05
