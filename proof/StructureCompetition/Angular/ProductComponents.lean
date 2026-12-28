module

public import StructureCompetition.Angular.Components

/-! Finite products of components give all components, with equality of the closed attainable sets. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {ι : Type*} {P X I : ι → Type*} [∀ i, TopologicalSpace (P i)]

theorem ComponentsOf.product {A : ∀ i, Set (P i)} {B : ∀ i, I i → Set (P i)}
    (h : ∀ i, ComponentsOf (A i) (B i)) :
    ComponentsOf (univ.pi A) (fun c : ∀ i, I i => univ.pi (fun i => B i (c i))) := by
  refine ⟨fun c => pi_mono (fun i _ => (h i).inside (c i)),
    fun c => isConnected_univ_pi.mpr (fun i => (h i).connected (c i)),?_,?_⟩
  · intro U hu hs
    have hv (i : ι) : ∃ j, Function.eval i '' U⊆B i j :=
      (h i).contains _ (hu.image _ (continuous_apply i).continuousOn) (by
        rintro _ ⟨p,hp,rfl⟩
        exact mem_univ_pi.mp (hs hp) i)
    choose g hg using hv
    exact ⟨g,fun p hp => mem_univ_pi.mpr (fun i => hg i (mem_image_of_mem _ hp))⟩
  intro c d ne
  rw [Set.disjoint_left]
  intro p hp hq
  apply ne
  funext i
  by_contra hi
  exact Set.disjoint_left.mp ((h i).separate _ _ hi) (mem_univ_pi.mp hp i) (mem_univ_pi.mp hq i)

variable [∀ i, TopologicalSpace (X i)] [Finite ι]

theorem stable_component_product (f : ∀ i, P i → X i) :
    ∃ e : (∀ i, ConnectedComponents (stableCore (f i))) ≃
        ConnectedComponents (stableCore (Pi.map f)), ∀ c,
      stableComponentSet (Pi.map f) (e c)=univ.pi (fun i => stableComponentSet (f i) (c i)) ∧
      closure (Pi.map f '' stableComponentSet (Pi.map f) (e c))=
        univ.pi (fun i => closure (f i '' stableComponentSet (f i) (c i))) := by
  have h := ComponentsOf.product (fun i => stable_components (f i))
  rw [←product_stable] at h
  obtain ⟨e,he⟩ := h.matching (stable_components (Pi.map f))
  exact ⟨e,fun c => ⟨(he c).symm,by rw [←he c,piMap_image_univ_pi,closure_pi_set]⟩⟩

theorem robust_component_product (f : ∀ i, P i → X i) :
    ∃ e : (∀ i, ConnectedComponents (robustLocus (f i))) ≃
        ConnectedComponents (robustLocus (Pi.map f)), ∀ c,
      componentSet (Pi.map f) (e c)=univ.pi (fun i => componentSet (f i) (c i)) ∧
      closure (Pi.map f '' componentSet (Pi.map f) (e c))=
        univ.pi (fun i => closure (f i '' componentSet (f i) (c i))) := by
  have h := ComponentsOf.product (fun i => robust_components (f i))
  rw [←product_robust] at h
  obtain ⟨e,he⟩ := h.matching (robust_components (Pi.map f))
  exact ⟨e,fun c => ⟨(he c).symm,by rw [←he c,piMap_image_univ_pi,closure_pi_set]⟩⟩

end
end StructureCompetition.Angular
