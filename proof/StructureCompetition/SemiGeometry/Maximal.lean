module

public import StructureCompetition.SemiGeometry.Loci

/-! Maximal strategies for continuous semialgebraic systems without extra topological premises. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable (he : IsEmbedding e) (hf : Continuous f)
variable (h : Semi (fun z => z ∈ Diagram e f))

include he h in
theorem robust_finite : Finite (ConnectedComponents (robustLocus f)) := by
  let g : robustLocus f → E := fun z => e z.val
  have hg : IsEmbedding g := he.comp IsEmbedding.subtypeVal
  apply finite_embedded hg
  have hh := semi_robust he h
  rw [image_eq_range] at hh
  exact hh

include he h in
theorem robust_component (c : ConnectedComponents (robustLocus f)) :
    IsOpen (componentSet f c) ∧ IsPathConnected (componentSet f c) := by
  let _ := locally_path_connected (semi_parameter h)
  let _ := he.toHomeomorph.symm.locallyPathConnectedSpace
  exact theorem1_component_isOpen_isPathConnected f c

include he hf h in
theorem closed_cover :
    (⋃ c : ConnectedComponents (robustLocus f), closure (f '' componentSet f c)) =
      closure (Set.range f) := by
  let _ := robust_finite he h
  exact theorem1_closed_outputs_cover f (dense_robust he hf h)

variable [Nonempty P]

include he hf h in
theorem robust_nonempty : Nonempty (ConnectedComponents (robustLocus f)) := by
  have hn : (closure (f '' robustLocus f)).Nonempty :=
    (dense_robust he hf h).symm ▸ (Set.range_nonempty f).closure
  obtain ⟨x,hx⟩ := Set.image_nonempty.mp hn.of_closure
  exact ⟨ConnectedComponents.mk ⟨x,hx⟩⟩

include he hf h in
theorem maximal_strategies {K : Set F} (hk : IsCompact K) (hn : K.Nonempty)
    {ι : Type*} [Nonempty ι] (A : ι → Set P) (ha : ∀ i, (A i).Nonempty)
    (hc : ∀ i, ∃ c : ConnectedComponents (robustLocus f), A i ⊆ closure (componentSet f c)) :
    (∀ j ≥ 1, W (fun c => f '' componentSet f c) K j ≤ W (fun i => f '' A i) K j) ∧
    (closure (⋃ i, f '' A i) = closure (Set.range f) →
      W_inf (fun i => f '' A i) K = W_inf (fun c => f '' componentSet f c) K ∧
      ∀ j ≥ 1,
        W (fun c => f '' componentSet f c) K j - W_inf (fun c => f '' componentSet f c) K ≤
        W (fun i => f '' A i) K j - W_inf (fun i => f '' A i) K) := by
  let _ := robust_nonempty he hf h
  exact theorem1_maximal_strategies f hf hk hn (dense_robust he hf h) A ha hc

include he hf h in
theorem attainability :
    Finite (ConnectedComponents (robustLocus f)) ∧
    Nonempty (ConnectedComponents (robustLocus f)) ∧
    (∀ c, (componentSet f c).Nonempty ∧ IsOpen (componentSet f c) ∧
      IsPathConnected (componentSet f c)) ∧
    closure (⋃ c, f '' componentSet f c) = closure (Set.range f) ∧
    (⋃ c, closure (f '' componentSet f c)) = closure (Set.range f) := by
  refine ⟨robust_finite he h,robust_nonempty he hf h,
    fun c => ⟨componentSet_nonempty _ _,robust_component he h c⟩,?_,closed_cover he hf h⟩
  rw [← image_iUnion,iUnion_componentSet]
  exact dense_robust he hf h

end

end StructureCompetition.SemiGeometry
