module

public import StructureCompetition.Symmetric.RawThinNativeSummary
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Identification with the Euclidean operator norm

The spectra used for all the operator-norm menus give exactly the norm
of the actual linear operator on the real or complex Euclidean space.
The L2 operator norm on matrices is scoped only in the last statements.
-/

@[expose] public section
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

theorem euclidean_mul_norm_le (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖Matrix.toEuclideanLin Y.1 x‖ ≤ opNormHerm 𝕜 n Y * ‖x‖ := by
  have hp := (opNormHerm 𝕜 n).nonneg Y
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp (norm_nonneg _)),mul_pow,
    ← sum_norm_sq_eigBasis Y,← sum_norm_sq_eigBasis Y x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2 (eigBasis Y i) x,
    toEuclideanLin_eigBasis, inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
    mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (abs_nonneg _) hp).mpr (abs_eigDesc_le_opNormHerm Y i)) (sq_nonneg _)

theorem opNormHerm_eq_euclidean (Y : HermMat 𝕜 n) :
    opNormHerm 𝕜 n Y = ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) Y.1‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) Y.1
  refine le_antisymm ?_ (T.opNorm_le_bound ((opNormHerm 𝕜 n).nonneg Y) (euclidean_mul_norm_le Y))
  have hi (i : Fin n) : |eigDesc Y i| ≤ ‖T‖ := by
    have h : ‖Matrix.toEuclideanLin Y.1 (eigBasis Y i)‖ ≤ ‖T‖ * ‖eigBasis Y i‖ :=
      T.le_opNorm _
    rwa [toEuclideanLin_eigBasis,norm_smul,RCLike.norm_ofReal,(eigBasis Y).orthonormal.1,
      mul_one,mul_one] at h
  by_cases hn : 0 < n
  · simpa only [opNormHerm,hn,↓reduceDIte] using
      max_le (hi ⟨0,hn⟩) (hi ⟨n-1,by omega⟩)
  · simpa only [opNormHerm,hn,↓reduceDIte] using norm_nonneg T

open scoped Matrix.Norms.L2Operator in
theorem opNormHerm_eq_l2Operator (Y : HermMat 𝕜 n) :
    opNormHerm 𝕜 n Y = ‖Y.1‖ :=
  (opNormHerm_eq_euclidean Y).trans (Matrix.l2_opNorm_toEuclideanCLM Y.1)

section Isometry
variable {P X Y ι : Type*} [TopologicalSpace P] [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem menu_errors_post_isometry (e : X ≃ᵢ Y) (S : ι → Set X) (K : Set X) :
    W_inf (fun i => e '' S i) (e '' K) = W_inf S K ∧
    ∀ j, W (fun i => e '' S i) (e '' K) j = W S K j := by
  have hc (U : Set X) : closure (e '' U) = e '' closure U :=
    (e.toHomeomorph.image_closure U).symm
  constructor
  · unfold W_inf globalClosure
    rw [← Set.image_iUnion, hc, Set.image_image]
    simp only [Metric.infDist_image e.isometry]
  · intro j
    unfold W menuErr menuPointErr strategyErr closedAttainable
    simp only [Set.image_image, hc, Metric.infDist_image e.isometry]

theorem robust_errors_post_isometry (e : X ≃ᵢ Y) (f : P → X) (K : Set X) :
    W_inf_R (e ∘ f) (e '' K) = W_inf_R f K ∧
    ∀ j, W_R (e ∘ f) (e '' K) j = W_R f K j := by
  obtain ⟨hi,hj⟩ := menu_errors_of_range_eq (component_images_post_homeomorph e.toHomeomorph f)
    (e '' K)
  obtain ⟨ha,hb⟩ := menu_errors_post_isometry e (fun c => f '' componentSet f c) K
  exact ⟨hi.trans ha,fun j => (hj j).trans (hb j)⟩

end Isometry

section MatrixL2
open scoped Matrix.Norms.L2Operator

/-- Identity isometry from the ambient Mathlib matrix L2 metric to the
model using the extreme eigenvalues. -/
noncomputable def opNormHermIsometry (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    HermMat 𝕜 n ≃ᵢ WithNorm (opNormHerm 𝕜 n) := by
  refine ⟨WithNorm.ofX (opNormHerm 𝕜 n), Isometry.of_dist_eq fun X Y => ?_⟩
  rw [WithNorm.dist_eq, dist_eq_norm]
  exact opNormHerm_eq_l2Operator (X-Y)

/-- Exact all-budget errors directly in Mathlib's L2 operator metric,
without a custom norm in the statement. -/
theorem effective_matrix_opNorm (𝕜 : Type*) [RCLike 𝕜] {m j : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hj : 1 ≤ j) :
    W_inf_R (effMap 𝕜 n m) (Metric.sphere (0 : HermMat 𝕜 n) 1) =
      (if m < n then 1 else 0) ∧
    W_R (effMap 𝕜 n m) (Metric.sphere (0 : HermMat 𝕜 n) 1) j =
      (if m < n ∨ m = n ∧ j ≤ n then 1 else 0) := by
  let e := opNormHermIsometry 𝕜 n
  have h := robust_errors_post_isometry e (effMap 𝕜 n m) (Metric.sphere 0 1)
  rw [e.image_sphere] at h
  obtain ⟨hi,hj'⟩ := effective_native_opNorm 𝕜 hn hm hj
  exact ⟨h.1.symm.trans hi,(h.2 j).symm.trans hj'⟩

/-- The same operator-metric conclusion for the unrestricted thin
network directly, with every positive menu size. -/
theorem raw_thin_matrix_opNorm (𝕜 : Type*) [RCLike 𝕜] {m j : ℕ} (h2 : 2 ≤ m)
    (hm : m < n) (hj : 1 ≤ j) :
    W_inf_R (rawMap (m := m)) (Metric.sphere (0 : HermMat 𝕜 n) 1) = 1 ∧
    W_R (rawMap (m := m)) (Metric.sphere (0 : HermMat 𝕜 n) 1) j = 1 := by
  let N := opNormHerm 𝕜 n
  let e := opNormHermIsometry 𝕜 n
  have h := robust_errors_post_isometry e (rawMap (m := m)) (Metric.sphere 0 1)
  rw [e.image_sphere] at h
  obtain ⟨ha,hb,hc⟩ := raw_thin_native_norm h2 hm N (Metric.sphere 0 1)
  obtain ⟨hi,hf⟩ := effective_native_opNorm 𝕜 (show 2 ≤ n by omega) (show 1 ≤ m by omega) hj
  rw [ite_eq_left hm] at hi
  rw [ite_eq_left (Or.inl hm)] at hf
  exact ⟨h.1.symm.trans (ha.trans (hb.symm.trans hi)),(h.2 j).symm.trans ((hc j).trans hf)⟩

end MatrixL2

end StructureCompetition.RankOneAtom
