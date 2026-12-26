module
public import StructureCompetition.StableCore.CoreEquivalence
public import StructureCompetition.SemiGeometry.Stabilization
public import StructureCompetition.Presentation
@[expose] public section
noncomputable section
open Set Filter Topology
namespace StructureCompetition
private theorem id_robust_all {A : Type*} [TopologicalSpace A] : robustLocus (id : A → A) = univ := by
  have hO : openLocus (id : A → A) = univ := by
    apply Set.eq_univ_of_forall
    intro p
    change IsOpenAtInTarget id p
    intro U hU
    rw [Set.image_id,Set.range_id,closure_univ,nhdsWithin_univ]
    exact hU
  simp [robustLocus,hO]

private theorem component_all_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : robustLocus f=univ) (x : A) :
    componentSet f (ConnectedComponents.mk (⟨x,hf.symm ▸ mem_univ x⟩ : robustLocus f)) = connectedComponent x := by
  let y : robustLocus f := ⟨x,hf.symm ▸ mem_univ x⟩
  have h : componentSet f (ConnectedComponents.mk y) = Subtype.val '' connectedComponent y := by
    ext p
    constructor
    · rintro ⟨hp,hm⟩
      exact ⟨⟨p,hp⟩,ConnectedComponents.coe_eq_coe'.mp hm,rfl⟩
    · rintro ⟨⟨q,hq⟩,hm,rfl⟩
      exact ⟨hq,ConnectedComponents.coe_eq_coe'.mpr hm⟩
  change componentSet f (ConnectedComponents.mk y)=_
  rw [h,← connectedComponentIn_eq_image (show x∈robustLocus f from y.property),hf,connectedComponentIn_univ]

/-- Actual covering components map onto the entire connected component below. -/
theorem covering_connectedComponent_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyConnectedSpace B] {q:A→B} (hq:IsCoveringMap q) (hs:Function.Surjective q) (x:A) :
    q '' connectedComponent x=connectedComponent (q x) := by
  have hqR : robustLocus ((id : B→B) ∘ q)=univ := by
    rw [theorem2_robustLocus_comp _ hq.continuous hq.isOpenMap hs,id_robust_all,preimage_univ]
  let c := ConnectedComponents.mk (⟨x,hqR.symm ▸ mem_univ x⟩ : robustLocus ((id:B→B) ∘ q))
  obtain ⟨d,hd⟩ := component_surj_of_isCoveringMap (id:B→B) hq hs c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
  change q '' componentSet ((id:B→B) ∘ q) c = componentSet id (ConnectedComponents.mk y) at hd
  have hleft : componentSet ((id:B→B) ∘ q) c=connectedComponent x := component_all_eq _ hqR x
  have hright : componentSet (id:B→B) (ConnectedComponents.mk y)=connectedComponent y.val := component_all_eq _ id_robust_all y.val
  rw [hleft,hright] at hd
  have hmem : q x ∈ connectedComponent y.val := hd ▸ ⟨x,mem_connectedComponent,rfl⟩
  exact hd.trans (connectedComponent_eq hmem)

variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
private theorem stable_component_image (f:P→X) (x:stableCore f) :
    stableComponentSet f (ConnectedComponents.mk x)=Subtype.val '' connectedComponent x := by
  unfold stableComponentSet
  congr 1
  ext y
  simp only [Set.mem_preimage,Set.mem_singleton_iff]
  exact ConnectedComponents.coe_eq_coe'

/-- Restriction to the actual stable core is a covering, even without openness of the core. -/
theorem stable_covering_exact (f:P→X) {q:Q→P} (hq:IsCoveringMap q) (hs:Function.Surjective q)
    [LocallyConnectedSpace (stableCore f)] :
    Set.range (fun c:ConnectedComponents (stableCore (f ∘ q)) => q '' stableComponentSet (f ∘ q) c)=
    Set.range (stableComponentSet f) := by
  have hM := stableCore_comp_open_surj f hq.continuous hq.isOpenMap hs
  let e : stableCore (f ∘ q) ≃ₜ (q ⁻¹' stableCore f) := Homeomorph.setCongr hM
  let r : stableCore (f ∘ q)→stableCore f := (stableCore f).restrictPreimage q ∘ e
  have hr : IsCoveringMap r := (hq.restrictPreimage (stableCore f)).comp_homeomorph e
  have hrs : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val
    have hxM : x∈stableCore (f ∘ q) := by rw [hM]; change q x ∈ stableCore f; rw [hx]; exact y.property
    exact ⟨⟨x,hxM⟩,Subtype.ext hx⟩
  have heq (x:stableCore (f ∘ q)) : q '' stableComponentSet (f ∘ q) (ConnectedComponents.mk x)=
      stableComponentSet f (ConnectedComponents.mk (r x)) := by
    rw [stable_component_image,stable_component_image,Set.image_image]
    change (fun x => (r x).val) '' connectedComponent x = _
    rw [← Set.image_image (Subtype.val : stableCore f→P) r (connectedComponent x),covering_connectedComponent_image hr hrs]
  ext C
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ConnectedComponents.mk (r x),(heq x).symm⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x,rfl⟩ := hrs y
    exact ⟨ConnectedComponents.mk x,heq x⟩
/-- Distinct true closed output sets agree, not just their envelope losses. -/
theorem stable_covering_closed_outputs (f:P→X) {q:Q→P} (hq:IsCoveringMap q) (hs:Function.Surjective q)
    [LocallyConnectedSpace (stableCore f)] :
    Set.range (fun c:ConnectedComponents (stableCore (f ∘ q)) => closure ((f ∘ q) '' stableComponentSet (f ∘ q) c)) =
    Set.range (fun c:ConnectedComponents (stableCore f) => closure (f '' stableComponentSet f c)) := by
  have h := stable_covering_exact f hq hs
  have hc := congrArg (Set.image (fun C:Set P=>closure (f '' C))) h
  simpa only [← Set.range_comp',Set.image_image,Function.comp_def] using hc

section CoveringErrors
variable {Y : Type*} [PseudoMetricSpace Y]
theorem stable_covering_errors (f:P→Y) {q:Q→P} (hq:IsCoveringMap q) (hs:Function.Surjective q)
    [LocallyConnectedSpace (stableCore f)] (K:Set Y) (hK:IsCompact K) (hne:K.Nonempty)
    [Nonempty (ConnectedComponents (stableCore f))]
    [Nonempty (ConnectedComponents (stableCore (f ∘ q)))] :
    (∀ j ≥ 1, W_M (f ∘ q) K j=W_M f K j) ∧ W_inf_M (f ∘ q) K=W_inf_M f K := by
  have h := stable_covering_closed_outputs f hq hs
  unfold W_M W_inf_M
  apply W_eq_of_mutual_domination _ _ hK hne
      (fun c => (stableComponentSet_nonempty (f ∘ q) c).image _)
      (fun c => (stableComponentSet_nonempty f c).image _)
  · intro c
    have hc : closure ((f ∘ q) '' stableComponentSet (f ∘ q) c) ∈
        Set.range (fun c:ConnectedComponents (stableCore f) => closure (f '' stableComponentSet f c)) := h ▸ ⟨c,rfl⟩
    obtain ⟨d,hd⟩:=hc
    exact ⟨d,by simpa only [closedAttainable] using hd.ge⟩
  · intro c
    have hc : closure (f '' stableComponentSet f c) ∈
        Set.range (fun c:ConnectedComponents (stableCore (f ∘ q)) => closure ((f ∘ q) '' stableComponentSet (f ∘ q) c)) := h.symm ▸ ⟨c,rfl⟩
    obtain ⟨d,hd⟩:=hc
    exact ⟨d,by simpa only [closedAttainable] using hd.ge⟩
end CoveringErrors
#print axioms stable_covering_closed_outputs
#print axioms stable_covering_errors
#print axioms covering_connectedComponent_image
#print axioms stable_covering_exact
end StructureCompetition
