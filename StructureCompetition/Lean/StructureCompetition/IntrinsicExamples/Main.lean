module

public import StructureCompetition.IntrinsicExamples.Embedding
public import StructureCompetition.IntrinsicExamples.Errors
public import StructureCompetition.IntrinsicExamples.Private

/-! INTRINSIC §§1–2. Explicit, unconditional presentation and redundancy examples. -/
@[expose] public section
namespace StructureCompetition.IntrinsicExamples
open Set Filter Topology RealProjection
open scoped Classical
noncomputable section

theorem coarsened_identity {L : Type*} [PseudoMetricSpace L] [ConnectedSpace L]
    {K : Set L} (compact : IsCompact K) (ne : K.Nonempty) :
    let f := (id : L → L)
    robustLocus f = univ ∧ stableCore f = univ ∧
    (∃ c, componentSet f c = univ ∧ ∀ d, d = c) ∧
    (∃ c, stableComponentSet f c = univ ∧ ∀ d, d = c) ∧
    (∀ j ≥ 1, W_R f K j = 0 ∧ W_M f K j = 0) ∧ W_inf_R f K = 0 ∧ W_inf_M f K = 0 := by
  intro f
  have fullR : robustLocus f = univ := open_full (fun s op => by simpa only [f,image_id] using op)
  have fullM : stableCore f = univ := (coarsening_id_single_strategy compact ne).1
  obtain ⟨c,allR,uniqR⟩ := identity_component (L:=L)
  obtain ⟨m,allM,_⟩ := connected_subset_stableCore_subset_component f isConnected_univ fullM.symm.subset
  have uniqM (d : ConnectedComponents (stableCore f)) : d = m := by
    by_contra h
    obtain ⟨x,hx⟩ := stableComponentSet_nonempty f d
    exact disjoint_left.mp (stableComponentSet_disjoint_of_ne f h) hx (allM trivial)
  let _ : Nonempty (ConnectedComponents (robustLocus f)) := ⟨c⟩
  let _ : Nonempty (ConnectedComponents (stableCore f)) := ⟨m⟩
  obtain ⟨zero,adaptive⟩ := identity_errors compact ne
  refine ⟨fullR,fullM,⟨c,allR,uniqR⟩,⟨m,Subset.antisymm (subset_univ _) allM,uniqM⟩,
    fun j hj => ⟨zero j hj,?_⟩,adaptive,?_⟩
  · rw [← W_M_eq_W_R_of_stableCore_eq_robustLocus f (fullM.trans fullR.symm) compact ne hj]
    exact zero j hj
  let S := fun i => f '' stableComponentSet f i
  have globalAll : globalClosure S = univ := by
    apply eq_univ_of_forall
    intro x
    exact subset_closure (mem_iUnion.mpr ⟨m,x,allM trivial,rfl⟩)
  refine le_antisymm ?_ (W_inf_nonneg S compact ne)
  change W_inf S K ≤ 0
  rw [W_inf,globalAll]
  apply csSup_le (ne.image _)
  rintro _ ⟨x,_,rfl⟩
  exact (Metric.infDist_zero_of_mem (mem_univ x)).le

theorem presentation_jump :
    Topology.IsEmbedding place ∧ Semi (fun z => z ∈ range place) ∧
    Semi (fun z : (ℝ × ℝ) × ℝ => ∃ u, place u = z.1 ∧ forget u = z.2) ∧
    Continuous forget ∧ IsOpenMap forget ∧ Function.Surjective forget ∧
    robustLocus forget = univ ∧
    (∃ e : Bool ≃ ConnectedComponents (robustLocus forget),
      ∀ b, componentSet forget (e b) = sheet b ∧ forget '' componentSet forget (e b) = half b) ∧
    W_R (id : ℝ → ℝ) targets 1 = 0 ∧ W_R forget targets 1 = 1/2 ∧
    W_R forget targets 2 = 0 ∧ W_inf_R (id : ℝ → ℝ) targets = 0 ∧
    W_inf_R forget targets = 0 := by
  obtain ⟨one,all⟩ := identity_errors targets_compact targets_live
  exact ⟨place_embedding,place_semi,forget_graph,forget_properties.1,forget_properties.2.1,
    forget_properties.2.2,forget_full,actual_sheets,one 1 le_rfl,upstairs_fixed,
    upstairs_two,all,upstairs_adaptive⟩

theorem gap_jump :
    Gamma (fun c => (id : ℝ → ℝ) '' componentSet id c) targets = 0 ∧
    Gamma (fun c => forget '' componentSet forget c) targets = 1/2 := by
  change W_R (id : ℝ → ℝ) targets 1 - W_inf_R (id : ℝ → ℝ) targets = 0 ∧
    W_R forget targets 1 - W_inf_R forget targets = 1/2
  obtain ⟨one,all⟩ := identity_errors targets_compact targets_live
  rw [one 1 le_rfl,all,upstairs_fixed,upstairs_adaptive,sub_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end
end StructureCompetition.IntrinsicExamples
