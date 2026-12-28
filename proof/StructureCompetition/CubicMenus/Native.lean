module

public import StructureCompetition.CubicMenus.Metric

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- The polynomial map with the target metric used by CUBIC-MENUS. -/
noncomputable def cubic (ht : 1 ≤ t) (a : ℝ) : HermitianMat 𝕜 n → Schatten 𝕜 n ht :=
  schattenEquiv 𝕜 n ht ∘ matPoly (cubicPoly a)

lemma cubic_loci (ht : 1 ≤ t) (a : ℝ) :
    stableCore (cubic (𝕜 := 𝕜) (n := n) ht a) = robustLocus (cubic ht a) := by
  rw [cubic,RankOneAtom.stableCore_post_homeomorph,RankOneAtom.robustLocus_post_homeomorph,
    stableCore_matPoly_eq_robustLocus]

lemma cubic_robust_nonempty (ht : 1 ≤ t) (a : ℝ) :
    Nonempty (ConnectedComponents (robustLocus (cubic (𝕜 := 𝕜) (n := n) ht a))) := by
  rw [cubic,RankOneAtom.robustLocus_post_homeomorph]
  infer_instance

lemma cubic_stable_nonempty (ht : 1 ≤ t) (a : ℝ) :
    Nonempty (ConnectedComponents (stableCore (cubic (𝕜 := 𝕜) (n := n) ht a))) := by
  rw [cubic_loci]
  exact cubic_robust_nonempty _ _

theorem normCut_union (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ht : 1 ≤ t) (ha : 0 < a) :
    ⋃ p : Fin (n+1), normCut (𝕜 := 𝕜) ht (2*a^3) p = Set.univ := by
  unfold normCut
  rw [← Set.image_iUnion,cut_union 𝕜 n ha,Set.image_univ,
    Set.range_eq_univ.mpr (schattenEquiv 𝕜 n ht).surjective]

/-- No minimax exchange. Every original member is dominated by one cut
independent of the target, and every cut is itself a component closure. -/
theorem cubic_menus (ht : 1 ≤ t) (ha : 0 < a) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hne : K.Nonempty) :
    W_inf_R (cubic ht a) K = 0 ∧ W_inf_M (cubic ht a) K = 0 ∧
    ∀ j : ℕ, 1 ≤ j → W_R (cubic ht a) K j = W (normCut ht (2*a^3)) K j ∧
      W_M (cubic ht a) K j = W (normCut ht (2*a^3)) K j := by
  let e := schattenEquiv 𝕜 n ht
  let P := cubicPoly a
  let S := fun c => e '' closure (compOutputs P c)
  let T := normCut (𝕜 := 𝕜) (n := n) ht (2*a^3)
  have hS : ∀ c, (S c).Nonempty :=
    fun c => (((componentSet_nonempty _ c).image _).closure).image _
  have hST : ∀ c, ∃ p, closedAttainable S c ⊆ closedAttainable T p := by
    intro c
    obtain ⟨p,hp⟩ := cut_of_component ha c
    exact ⟨p,closure_mono (Set.image_mono hp)⟩
  have hTS : ∀ p, ∃ c, closedAttainable T p ⊆ closedAttainable S c := by
    intro p
    obtain ⟨c,_,hc⟩ := component_of_cut (𝕜 := 𝕜) ha p
    refine ⟨c,closure_mono (Set.image_mono hc.symm.subset)⟩
  obtain ⟨hw,hwi⟩ := W_eq_of_mutual_domination S T hK hne hS
    (normCut_nonempty ht ha) hST hTS
  obtain ⟨hi,hj⟩ := RankOneAtom.robust_errors_post_homeomorph e (matPoly P) K
  have hzero : W_inf T K = 0 := by
    apply le_antisymm _ (W_inf_nonneg T hK hne)
    apply csSup_le (hne.image _)
    rintro _ ⟨x,_,rfl⟩
    change Metric.infDist x (closure (⋃ p, T p)) ≤ 0
    rw [show (⋃ p, T p) = Set.univ from normCut_union 𝕜 n ht ha,closure_univ,
      Metric.infDist_zero_of_mem (Set.mem_univ _)]
  have hr : W_inf_R (cubic ht a) K = 0 := hi.trans (hwi.trans hzero)
  refine ⟨hr,?_,fun j h => ?_⟩
  · unfold W_inf_R componentSet at hr
    unfold W_inf_M stableComponentSet
    rw [cubic_loci]
    convert hr using 2
    funext c
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩,hxy,rfl⟩
      exact ⟨hy,hxy⟩
    · rintro ⟨hx,hxy⟩
      exact ⟨⟨x,hx⟩,hxy,rfl⟩
  · have := cubic_robust_nonempty (𝕜 := 𝕜) (n := n) ht a
    have := cubic_stable_nonempty (𝕜 := 𝕜) (n := n) ht a
    have hrj : W_R (cubic ht a) K j = W T K j := (hj j).trans (hw j h)
    exact ⟨hrj,(W_M_eq_W_R_of_stableCore_eq_robustLocus _ (cubic_loci ht a)
      hK hne h).symm.trans hrj⟩

/-- For an empty upstairs index type no nonempty menu exists. Each
comparison is stated for the corresponding admissible presentations,
without imposing either an open map condition or finite components. -/
theorem cubic_presentation_minimality (ht : 1 ≤ t) (ha : 0 < a)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hc : Continuous q) (hs : Function.Surjective q) {j : ℕ} (hj : 1 ≤ j) :
    W_inf_target (cubic ht a ∘ q) K = 0 ∧
    (Nonempty (ConnectedComponents (robustLocus (cubic ht a ∘ q))) →
      W (normCut ht (2*a^3)) K j ≤ W_R (cubic ht a ∘ q) K j) ∧
    (Nonempty (ConnectedComponents (stableCore (cubic ht a ∘ q))) →
      W (normCut ht (2*a^3)) K j ≤ W_M (cubic ht a ∘ q) K j) := by
  have := cubic_stable_nonempty (𝕜 := 𝕜) (n := n) ht a
  have he := ((cubic_menus ht ha hK hne).2.2 j hj).2
  refine ⟨?_,fun h => he.symm.trans_le (W_M_le_W_R_comp _ hc hs hK hne hj),
    fun h => he.symm.trans_le (W_M_le_W_M_comp _ hc hs hK hne hj)⟩
  have hf : Function.Surjective (cubic ht a ∘ q) :=
    ((schattenEquiv 𝕜 n ht).surjective.comp (surjective_matPoly (cubicPoly a))).comp hs
  rw [W_inf_target,Set.range_eq_univ.mpr hf,closure_univ]
  have hz (x : Schatten 𝕜 n ht) : Metric.infDist x Set.univ = 0 :=
    Metric.infDist_zero_of_mem (Set.mem_univ _)
  simp only [hz]
  apply le_antisymm (csSup_le (hne.image _) ?_) (Real.sSup_nonneg ?_) <;>
    rintro _ ⟨_,_,rfl⟩ <;> exact le_rfl

end StructureCompetition.CubicMenus
