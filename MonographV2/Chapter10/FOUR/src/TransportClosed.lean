import Transport
open Set Filter Topology
open scoped Topology
namespace MF01.Transport
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem targetClosedEmbedding (e : Y → Z) (he : IsClosedEmbedding e) (f : X → Y) (x : X) :
    RelOpenAt (e ∘ f) x ↔ RelOpenAt f x := by
  have hr : range (e ∘ f) = e '' range f := by rw [range_comp]
  have hc : closure (range (e ∘ f)) = e '' closure (range f) := by
    rw [hr, he.closure_image_eq]
  have hm : map e (𝓝[closure (range f)] f x) = 𝓝[closure (range (e ∘ f))] (e (f x)) := by
    rw [hc,he.isEmbedding.map_nhdsWithin_eq]
  constructor
  · intro h U hU
    have hh := h U hU
    change (e ∘ f) '' U ∈ 𝓝[closure (range (e ∘ f))] (e (f x)) at hh
    rw [image_comp,← hm,mem_map] at hh
    rwa [preimage_image_eq _ he.injective] at hh
  · intro h U hU
    change (e ∘ f) '' U ∈ 𝓝[closure (range (e ∘ f))] (e (f x))
    rw [image_comp,← hm,mem_map,preimage_image_eq _ he.injective]
    exact h U hU

theorem sourceDenseClosure {S : Set X} (hd : Dense S) (f : X → Y) (hf : Continuous f) :
    closure (range (fun x : S => f x.val)) = closure (range f) := by
  have hr : range (fun x : S => f x.val) = f '' S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  rw [hr]
  apply subset_antisymm
  · exact closure_mono (image_subset_range _ _)
  · apply closure_minimal _ isClosed_closure
    rw [← image_univ,← hd.closure_eq]
    exact image_closure_subset_closure_image hf

theorem sourceOpenRestriction {S : Set X} (ho : IsOpen S) (f : X → Y)
    (hc : closure (range (fun x : S => f x.val)) = closure (range f)) (x : S) :
    RelOpenAt (fun y : S => f y.val) x ↔ RelOpenAt f x.val := by
  let i : S → X := Subtype.val
  have hm : map i (𝓝 x) = 𝓝 x.val := ho.isOpenEmbedding_subtypeVal.map_nhds_eq x
  constructor
  · intro h U hU
    have hu : i ⁻¹' U ∈ 𝓝 x := by
      rw [← mem_map, hm]; exact hU
    have hh := h _ hu
    rw [hc] at hh
    exact mem_of_superset hh (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a.val,ha,rfl⟩)
  · intro h U hU
    have hu : i '' U ∈ 𝓝 x.val := by
      rw [← hm,mem_map,preimage_image_eq _ Subtype.val_injective]
      exact hU
    have hh := h _ hu
    rw [hc]
    exact mem_of_superset hh (by
      rintro _ ⟨a,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨b,hb,rfl⟩)

theorem sourceOpenDense {S : Set X} (ho : IsOpen S) (hd : Dense S)
    (f : X → Y) (hf : Continuous f) (x : S) :
    RelOpenAt (fun y : S => f y.val) x ↔ RelOpenAt f x.val :=
  sourceOpenRestriction ho f (sourceDenseClosure hd f hf) x

#print axioms targetClosedEmbedding
#print axioms sourceDenseClosure
#print axioms sourceOpenRestriction
#print axioms sourceOpenDense
end MF01.Transport
