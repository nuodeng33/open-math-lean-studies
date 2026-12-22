module

public import StructureCompetition.SemiGeometry.Stabilization
public import StructureCompetition.StableCore.CoreEquivalence

/-! Stable components and the adaptive error without a density or finiteness hypothesis. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable (he : IsEmbedding e) (hf : Continuous f) (h : Semi (fun z => z ∈ Diagram e f))

include he h

theorem stable_component (c : ConnectedComponents (stableCore f)) :
    IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set (stableCore f)) ∧
    IsPathConnected (stableComponentSet f c) := by
  let _ := stable_local he h
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  have hh : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set (stableCore f)) =
      connectedComponent x := Set.ext fun _ => ConnectedComponents.coe_eq_coe'
  rw [stableComponentSet,hh]
  exact ⟨isOpen_connectedComponent,
    (isOpen_connectedComponent.isConnected_iff_isPathConnected.mp isConnected_connectedComponent).image
      continuous_subtypeVal⟩

include hf

theorem dense_stable : closure (f '' stableCore f) = closure (Set.range f) :=
  dense_stableCore_of_dense_robustLocus f (dense_robust he hf h)

theorem stable_cover :
    (⋃ c, closure (f '' stableComponentSet f c)) = closure (Set.range f) := by
  let _ := stable_finite he h
  exact stableCore_closed_outputs_cover f (dense_stable he hf h)

theorem stable_nonempty [Nonempty P] : Nonempty (ConnectedComponents (stableCore f)) := by
  have hn : (closure (f '' stableCore f)).Nonempty :=
    (dense_stable he hf h).symm ▸ (Set.range_nonempty f).closure
  obtain ⟨x,hx⟩ := Set.image_nonempty.mp hn.of_closure
  exact ⟨ConnectedComponents.mk ⟨x,hx⟩⟩

theorem adaptive (K : Set F) :
    W_inf_R f K = W_inf_target f K ∧ W_inf_M f K = W_inf_target f K :=
  ⟨W_inf_R_eq_target _ _ (dense_robust he hf h),W_inf_M_eq_target _ _ (dense_stable he hf h)⟩

end

end StructureCompetition.SemiGeometry
