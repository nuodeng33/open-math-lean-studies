module

public import StructureCompetition.MatrixPolynomial.LeadingSign
public import StructureCompetition.MatrixPolynomial.GlobalPresentation

/-!
# Transport of actual menus by output isometries

No new strategy labels are introduced. After identifying the robust
loci, the component indices coincide. The distance to each component
output, every finite-menu error, and the extended worst error on all
outputs are preserved.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace StructureCompetition.MatrixPolynomial

open Set Filter

section Transport

variable {X Y Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [TopologicalSpace Z]

theorem output_open_isometry (e : X ≃ᵢ Y) {f : Z → X} (hs : Function.Surjective f) :
    openLocus (e ∘ f) = openLocus f := by
  have hs' : Function.Surjective (e ∘ f) := e.surjective.comp hs
  have he (x : X) : map e (𝓝 x) = 𝓝 (e x) := e.toHomeomorph.map_nhds_eq x
  ext z
  simp only [openLocus,Set.mem_ofPred_eq,IsOpenAtInTarget,hs.range_eq,hs'.range_eq,
    closure_univ,nhdsWithin_univ,Set.image_comp]
  simp only [Function.comp_apply,← he,Filter.mem_map,
    Set.preimage_image_eq _ e.injective]

theorem output_robust_isometry (e : X ≃ᵢ Y) {f : Z → X} (hs : Function.Surjective f) :
    robustLocus (e ∘ f) = robustLocus f :=
  congrArg interior (output_open_isometry e hs)

theorem isometry_point_error (e : X ≃ᵢ Y) (S : ι → Set X)
    (T : Finset ι) (hT : T.Nonempty) (x : X) :
    menuPointErr (fun i => e '' S i) T hT (e x) = menuPointErr S T hT x := by
  unfold menuPointErr
  apply Finset.inf'_congr hT rfl
  intro i _
  rw [strategyErr_eq_infDist_S,strategyErr_eq_infDist_S]
  exact Metric.infDist_image e.isometry

theorem isometry_menu_errors (e : X ≃ᵢ Y) (S : ι → Set X) (K : Set X) :
    W_inf (fun i => e '' S i) (e '' K) = W_inf S K ∧
    ∀ j, W (fun i => e '' S i) (e '' K) j = W S K j := by
  constructor
  · unfold W_inf globalClosure
    rw [← Set.image_iUnion, Set.image_image]
    simp only [Metric.infDist_closure,Metric.infDist_image e.isometry]
  · intro j
    unfold W menuErr
    simp only [Set.image_image, isometry_point_error]

theorem isometry_global_errors (e : X ≃ᵢ Y) (S : ι → Set X) (j : ℕ) :
    globalW (fun i => e '' S i) j = globalW S j := by
  unfold globalW
  apply iInf_congr
  intro T
  let F := fun y => ENNReal.ofReal (menuPointErr (fun i => e '' S i) T.1 T.2.1 y)
  change (⨆ y, F y) = _
  rw [← e.surjective.iSup_comp F]
  simp only [F,isometry_point_error,globalMenuErr]

theorem output_menu_isometry (e : X ≃ᵢ Y) {f : Z → X} (hs : Function.Surjective f) (K : Set X) :
    W_inf_R (e ∘ f) (e '' K) = W_inf_R f K ∧
    ∀ j, W_R (e ∘ f) (e '' K) j = W_R f K j := by
  unfold W_inf_R W_R componentSet
  rw [output_robust_isometry e hs]
  simp only [Set.image_comp]
  exact isometry_menu_errors e _ K

theorem output_global_isometry (e : X ≃ᵢ Y) {f : Z → X} (hs : Function.Surjective f) (j : ℕ) :
    globalW_R (e ∘ f) j = globalW_R f j := by
  unfold globalW_R componentSet
  rw [output_robust_isometry e hs]
  simp only [Set.image_comp]
  exact isometry_global_errors e _ j

end Transport

namespace OddRealPoly

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : OddRealPoly)

theorem robust_evaluate :
    robustLocus (P.evaluate (𝕜 := 𝕜) (n := n)) = robustLocus (matPoly P.positive) := by
  rw [evaluate, output_robust_isometry _ (surjective_matPoly P.positive)]

theorem stable_evaluate :
    stableCore (P.evaluate (𝕜 := 𝕜) (n := n)) = robustLocus P.evaluate := by
  refine Subset.antisymm ((stableCore_subset_openLocus _).trans ?_) (robustLocus_subset_stableCore _)
  rw [robust_evaluate, evaluate, output_open_isometry _ (surjective_matPoly P.positive),
    robustLocus_eq_openLocus_matPoly]

/-- The spectrum is tested using the original polynomial, including
its strict turning points and any collisions of distinct values. -/
theorem loci :
    let f := P.evaluate (𝕜 := 𝕜) (n := n)
    robustLocus f = stableCore f ∧ stableCore f = openLocus f ∧
    openLocus f = {A |
      (∀ i, ¬ P.turns (HermitianMat.sortedEig A i)) ∧
      (∀ i j, HermitianMat.sortedEig A i ≠ HermitianMat.sortedEig A j →
        P.p.eval (HermitianMat.sortedEig A i) ≠ P.p.eval (HermitianMat.sortedEig A j))} := by
  dsimp only
  rw [P.stable_evaluate, P.robust_evaluate, evaluate,
    output_open_isometry _ (surjective_matPoly P.positive), robustLocus_eq_openLocus_matPoly]
  simp only [P.turns_iff,ne_eq,P.eval_injective_iff,true_and]
  exact (matPoly_loci_strict P.positive).2.2

end OddRealPoly

end StructureCompetition.MatrixPolynomial
