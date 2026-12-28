module

public import StructureCompetition.Angular.VertexMenus

/-! Pointwise relative openness on finite products and projections of arbitrary open restrictions. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {ι : Type*} {P X : ι → Type*}
variable [∀ i, TopologicalSpace (P i)] [∀ i, TopologicalSpace (X i)] [Finite ι]
variable {f : ∀ i, P i → X i} {A : ∀ i, Set (P i)} {p : ∀ i, P i}

omit [∀ i, TopologicalSpace (P i)] in
lemma target_product (f : ∀ i, P i → X i) (p : ∀ i, P i) :
    𝓝[closure (range (Pi.map f))] (Pi.map f p)=
      Filter.pi (fun i => 𝓝[closure (range (f i))] (f i (p i))) := by
  rw [range_piMap,closure_pi_set,nhdsWithin_pi_univ_eq]
  rfl

theorem product_open (h : ∀ i, IsOpenAtOnInTarget (f i) (A i) (p i)) :
    IsOpenAtOnInTarget (Pi.map f) (univ.pi A) p := by
  refine ⟨mem_univ_pi.mpr (fun i => (h i).1),?_⟩
  intro U hu
  rw [nhdsWithin_pi_univ_eq] at hu
  obtain ⟨I,_,V,hv,hs⟩ := Filter.mem_pi.mp hu
  have he : univ.pi V ⊆ U := fun _ hx => hs (fun i _ => mem_univ_pi.mp hx i)
  apply Filter.mem_of_superset _ (image_mono he)
  rw [piMap_image_univ_pi,target_product]
  exact Filter.mem_pi.mpr ⟨univ,finite_univ,_,fun i => (h i).2 _ (hv i),Subset.rfl⟩

theorem project_open {S : Set (∀ i, P i)} (h : IsOpenAtOnInTarget (Pi.map f) S p) (i : ι) :
    IsOpenAtOnInTarget (f i) (Function.eval i '' S) (p i) := by
  apply (mem_glaeserStep_iff (f i) _ _).mpr
  refine ⟨mem_image_of_mem _ h.1,?_⟩
  intro U hu
  let L (j : ι) := 𝓝[closure (range (f j))] (f j (p j))
  have hn (j : ι) : (L j).NeBot :=
    nhdsWithin_neBot_of_mem (subset_closure (Set.mem_range_self _))
  have hv := ((mem_glaeserStep_iff (Pi.map f) S p).mp h).2 _
    ((continuous_apply i).continuousAt hu)
  rw [target_product] at hv
  change f i '' (U∩Function.eval i '' S)∈L i
  rw [←Filter.map_eval_pi L i,Filter.mem_map]
  apply Filter.mem_of_superset hv
  rintro _ ⟨q,⟨hq,hs⟩,rfl⟩
  exact ⟨q i,⟨hq,mem_image_of_mem _ hs⟩,rfl⟩

end
end StructureCompetition.Angular
