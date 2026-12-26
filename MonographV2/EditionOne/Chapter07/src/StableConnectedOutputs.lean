module
public import StructureCompetition.StableCore.CoreEquivalence
@[expose] public section
noncomputable section
open Set Filter Topology
namespace StructureCompetition
variable {P Q X:Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]

/-- Actual preimage of a connected set is connected for an open surjection
with connected fibers, as used in the manuscript's refinement proof. -/
private theorem open_connected_preimage_exact {q:Q→P} (ho:IsOpenMap q) (hs:Function.Surjective q)
    (hf:∀ p:P,IsConnected (q ⁻¹' {p})) {C:Set P} (hC:IsConnected C) : IsConnected (q ⁻¹' C) := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩:=hC.nonempty
    obtain ⟨u,rfl⟩:=hs p
    exact ⟨u,hp⟩
  · intro U V hU hV hsub hmeetU hmeetV
    have hCov : C⊆q '' U∪q '' V := by
      intro p hp
      obtain ⟨u,rfl⟩:=hs p
      rcases hsub hp with hu|hu
      · exact Or.inl ⟨u,hu,rfl⟩
      · exact Or.inr ⟨u,hu,rfl⟩
    have hu : (C∩q '' U).Nonempty := by obtain ⟨u,huC,huU⟩:=hmeetU; exact ⟨q u,huC,u,huU,rfl⟩
    have hv : (C∩q '' V).Nonempty := by obtain ⟨u,huC,huV⟩:=hmeetV; exact ⟨q u,huC,u,huV,rfl⟩
    obtain ⟨p,hp,⟨u,hu,huq⟩,⟨v,hv,hvq⟩⟩:=hC.isPreconnected (q '' U) (q '' V) (ho _ hU) (ho _ hV) hCov hu hv
    have hfs : q ⁻¹' {p}⊆U∪V := fun w hw=>hsub (show q w∈C from (show q w=p from hw).symm ▸ hp)
    obtain ⟨w,hw,hwUV⟩:=(hf p).isPreconnected U V hU hV hfs ⟨u,huq,hu⟩ ⟨v,hvq,hv⟩
    refine ⟨w,?_,hwUV⟩
    change q w∈C
    rwa [show q w=p from hw]

theorem stable_connected_outputs (f:P→X) {q:Q→P} (hc:Continuous q) (ho:IsOpenMap q)
    (hs:Function.Surjective q) (hf:∀ p:P,IsConnected (q ⁻¹' {p})) :
    Set.range (fun c:ConnectedComponents (stableCore (f ∘ q))=>q '' stableComponentSet (f ∘ q) c)=Set.range (stableComponentSet f) := by
  have hM:=stableCore_comp_open_surj f hc ho hs
  have hpre (c:ConnectedComponents (stableCore f)) : ∃ d:ConnectedComponents (stableCore (f ∘ q)),
      q ⁻¹' stableComponentSet f c ⊆ stableComponentSet (f ∘ q) d := by
    have hA:=open_connected_preimage_exact ho hs hf (isConnected_stableComponentSet f c)
    have hAs : q ⁻¹' stableComponentSet f c⊆stableCore (f ∘ q) := by
      rw [hM]; exact preimage_mono (stableComponentSet_subset_stableCore f c)
    obtain ⟨d,hd,_⟩:=connected_subset_stableCore_subset_component (f ∘ q) hA hAs
    exact ⟨d,hd⟩
  have honto (d:ConnectedComponents (stableCore (f ∘ q))) : ∃ c:ConnectedComponents (stableCore f),
      q '' stableComponentSet (f ∘ q) d=stableComponentSet f c := by
    obtain ⟨c,hsub,_⟩:=stableComponent_maps_into f hc hs d
    obtain ⟨d',hd'⟩:=hpre c
    have hdd : d=d' := by
      by_contra hne
      obtain ⟨x,hx⟩:=stableComponentSet_nonempty (f ∘ q) d
      exact (Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne (f ∘ q) hne)) hx (hd' (hsub ⟨x,hx,rfl⟩))
    refine ⟨c,Subset.antisymm hsub ?_⟩
    intro p hp
    obtain ⟨x,rfl⟩:=hs p
    exact ⟨x,hdd.symm ▸ hd' hp,rfl⟩
  ext C
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨c,hc'⟩:=honto d
    exact ⟨c,hc'.symm⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨d,hd⟩:=hpre c
    obtain ⟨c',hc'⟩:=honto d
    have hcc : c=c' := by
      by_contra hne
      obtain ⟨p,hp⟩:=stableComponentSet_nonempty f c
      obtain ⟨x,rfl⟩:=hs p
      exact (Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hne)) hp (hc' ▸ ⟨x,hd hp,rfl⟩)
    exact ⟨d,hcc.symm ▸ hc'⟩
#print axioms stable_connected_outputs
end StructureCompetition
