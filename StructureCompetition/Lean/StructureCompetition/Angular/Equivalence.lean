module

public import StructureCompetition.Angular.SectorOutputs

/-! Transport the open restrictions and closed component outputs under arbitrary changes of target coordinates. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P X Y I : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
  {f : P → X} {A : Set P} {B : I → Set P}

theorem open_target (hs : Function.Surjective f) (e : X ≃ₜ Y)
    (h : IsOpenMap (restrictToTarget f A)) : IsOpenMap (restrictToTarget (e ∘ f) A) := by
  rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep] at h ⊢
  intro x hx
  refine (mem_glaeserStep_iff _ _ _).mpr ⟨hx,fun U hu => ?_⟩
  have hv := ((mem_glaeserStep_iff f A x).mp (h hx)).2 _ hu
  rw [hs.range_eq,closure_univ,nhdsWithin_univ] at hv
  rw [(e.surjective.comp hs).range_eq,closure_univ,nhdsWithin_univ,image_comp]
  exact e.isOpenMap.image_mem_nhds hv

theorem stable_target (hs : Function.Surjective f) (e : X ≃ₜ Y) :
    stableCore (e ∘ f)=stableCore f := by
  refine Set.Subset.antisymm ?_ (subset_stableCore_of_isOpenMap _
    (open_target hs e (isOpenMap_restrictToTarget_stableCore f)))
  have hh := open_target (e.surjective.comp hs) e.symm
    (isOpenMap_restrictToTarget_stableCore (e ∘ f))
  rw [show e.symm ∘ (e ∘ f)=f by funext x;simp] at hh
  exact subset_stableCore_of_isOpenMap _ hh

theorem ComponentsOf.target (h : ComponentsOf (stableCore f) B)
    (hs : Function.Surjective f) (e : X ≃ₜ Y) : ComponentsOf (stableCore (e ∘ f)) B := by
  rw [stable_target hs e]
  exact h

theorem ComponentsOf.closed_output (h : ComponentsOf (stableCore f) B)
    (hs : Function.Surjective f) (e : X ≃ₜ Y) :
    ∃ g : I ≃ ConnectedComponents (stableCore (e ∘ f)), ∀ i,
      B i=stableComponentSet (e ∘ f) (g i) ∧
      closure ((e ∘ f) '' stableComponentSet (e ∘ f) (g i))=e '' closure (f '' B i) := by
  obtain ⟨g,hg⟩ := (h.target hs e).matching (stable_components _)
  exact ⟨g,fun i => ⟨hg i,by rw [←hg i,image_comp,e.image_closure]⟩⟩

end
end StructureCompetition.Angular
