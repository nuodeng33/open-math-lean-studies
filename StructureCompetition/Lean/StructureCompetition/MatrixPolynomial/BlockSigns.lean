module

public import StructureCompetition.MatrixPolynomial.BlockAnalytic
public import StructureCompetition.MatrixPolynomial.LeadingSignNorm

/-! Mixed signs in independently ordered polynomial blocks. -/
@[expose] public section
namespace StructureCompetition.MatrixPolynomial

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) 𝕜
local notation "Herm" => (hermitianSubmodule 𝕜 n)
noncomputable section

variable {ι : Type*} [Fintype ι]

def realSignedMap (P : OddRealPoly) (A : Herm) : Herm :=
  asHerm (P.evaluate ⟨A.val,A.property⟩)

theorem signed_analytic (P : OddRealPoly) (A : hermitianSubmodule 𝕜 n) :
    AnalyticAt ℝ (realSignedMap P) A := by
  by_cases h : 0 < P.p.leadingCoeff
  · have he : (realSignedMap P : Herm → Herm) = realMatrixMap P.positive := by
      funext B
      unfold realSignedMap OddRealPoly.evaluate OddRealPoly.matrixSign
      rw [ite_eq_left h]
      rfl
    rw [he]
    exact realMatrix_analytic _ _
  · have he : (realSignedMap P : Herm → Herm) = -realMatrixMap P.positive := by
      funext B
      unfold realSignedMap OddRealPoly.evaluate OddRealPoly.matrixSign
      rw [ite_eq_right h]
      rfl
    rw [he]
    exact (realMatrix_analytic _ _).neg

def signedBlock (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddRealPoly) :
    (∀ i, HermitianMat 𝕜 (d i)) → ∀ i, HermitianMat 𝕜 (d i) :=
  Pi.map fun i => (P i).evaluate

theorem signed_block_analytic {d : ι → ℕ} (P : ι → OddRealPoly) (A : BlockSpace 𝕜 d) :
    AnalyticAt ℝ (fun B : BlockSpace 𝕜 d =>
      fun i => asHerm (signedBlock 𝕜 d P (fun j => ⟨(B j).val,(B j).property⟩) i)) A := by
  refine AnalyticAt.pi (f := fun i (B : BlockSpace 𝕜 d) => realSignedMap (P i) (B i)) ?_
  intro i
  let E : BlockSpace 𝕜 d →L[ℝ] hermitianSubmodule 𝕜 (d i) := ContinuousLinearMap.proj i
  exact (signed_analytic (P i) (E A)).comp (E.analyticAt A)

def blockSigns (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddRealPoly) :
    (∀ i, HermitianMat 𝕜 (d i)) ≃ᵢ ∀ i, HermitianMat 𝕜 (d i) where
  toEquiv := Equiv.piCongrRight fun i => (P i).matrixSign.toEquiv
  isometry_toFun := Isometry.piMap (fun i => (P i).matrixSign)
    (fun i => (P i).matrixSign.isometry)

variable (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddRealPoly)

lemma blockSigns_zero : blockSigns 𝕜 d P 0 = 0 :=
  funext fun i => (P i).matrixSign_zero

theorem signed_block_eq :
    signedBlock 𝕜 d P = blockSigns 𝕜 d P ∘ blockMap 𝕜 d (fun i => (P i).positive) := rfl

theorem signed_block_loci :
    stableCore (signedBlock 𝕜 d P) = robustLocus (signedBlock 𝕜 d P) ∧
    robustLocus (signedBlock 𝕜 d P) = openLocus (signedBlock 𝕜 d P) ∧
    robustLocus (signedBlock 𝕜 d P) = Set.univ.pi (fun i => robustLocus (P i).evaluate) := by
  let f := fun i => (P i).evaluate (𝕜 := 𝕜) (n := d i)
  have hs : ∀ i, Function.Surjective (f i) := fun i => (P i).surjective_evaluate
  have he : ∀ i, robustLocus (f i) = openLocus (f i) := fun i =>
    (P i).loci.1.trans (P i).loci.2.1
  refine ⟨pi_stable_eq f hs he,?_,pi_robustLocus f hs⟩
  rw [signed_block_eq,output_robust_isometry _ (blockMap_surjective _ _ _),
    output_open_isometry _ (blockMap_surjective _ _ _)]
  exact (blockMap_loci _ _ _).2.1

lemma signed_policy (K : Set (∀ i, HermitianMat 𝕜 (d i))) (j : ℕ) :
    W_M (signedBlock 𝕜 d P) K j = W_R (signedBlock 𝕜 d P) K j := by
  let f := signedBlock 𝕜 d P
  have he (c : ConnectedComponents (robustLocus f)) :
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) = componentSet f c := by
    ext x
    exact ⟨by rintro ⟨⟨y,hy⟩,hc,rfl⟩; exact ⟨hy,hc⟩,
      by rintro ⟨hx,hc⟩; exact ⟨⟨x,hx⟩,hc,rfl⟩⟩
  change locusMenu f K j (stableCore f) = W_R f K j
  rw [show stableCore f = robustLocus f from (signed_block_loci 𝕜 d P).1]
  simp only [locusMenu,he,W_R]

theorem signed_block_curves [Nonempty ι] (hd : ∀ i, 1 ≤ d i)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    let f := signedBlock 𝕜 d P
    let τ := fun i => (P i).coverCount δ (Set.Icc (-R) R)
    let k := ∏ i, Nat.choose (d i + τ i - 1) (d i)
    let kS := k - ∏ i, blockInteriorCount (d i) (τ i)
    (W_R f (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (W_R f (Metric.sphere 0 R) j ≤ δ ↔ kS ≤ j) ∧
    (W_M f (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (W_M f (Metric.sphere 0 R) j ≤ δ ↔ kS ≤ j) := by
  let p := fun i => (P i).positive
  have ht := output_menu_isometry (blockSigns 𝕜 d P) (blockMap_surjective 𝕜 d p)
  have hb := (ht (Metric.closedBall 0 R)).2 j
  have hs := (ht (Metric.sphere 0 R)).2 j
  rw [IsometryEquiv.image_closedBall,blockSigns_zero] at hb
  rw [IsometryEquiv.image_sphere,blockSigns_zero] at hs
  obtain ⟨hb',hs',_⟩ := block_native_curves 𝕜 d p hd hR hδ hj
  dsimp only
  rw [signed_policy,signed_policy,signed_block_eq,hb,hs]
  simp only [OddRealPoly.coverCount_ball _ _ hδ]
  exact ⟨hb',hs',hb',hs'⟩

end

end StructureCompetition.MatrixPolynomial
