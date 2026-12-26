import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions.SumProd
open Set Filter Topology
open scoped Topology
namespace MF01.Transport
variable {X Y Z P Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace P] [TopologicalSpace Q]

def RelOpenAt (f : X → Y) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝[closure (range f)] (f x)

theorem sourceHomeo (e : X ≃ₜ Y) (f : Y → Z) (x : X) :
    RelOpenAt (f ∘ e) x ↔ RelOpenAt f (e x) := by
  have hr : range (f ∘ e) = range f := by
    ext z; constructor
    · rintro ⟨a, rfl⟩; exact ⟨e a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨e.symm a, by simp⟩
  constructor
  · intro h U hU
    have hn : e ⁻¹' U ∈ 𝓝 x := e.continuous.continuousAt hU
    have hh := h _ hn
    rwa [hr, image_comp, image_preimage_eq _ e.surjective] at hh
  · intro h U hU
    have hn : e '' U ∈ 𝓝 (e x) := by
      rw [← e.map_nhds_eq]
      rw [mem_map, preimage_image_eq _ e.injective]; exact hU
    have hh := h _ hn
    change (f ∘ e) '' U ∈ 𝓝[closure (range (f ∘ e))] (f (e x))
    rwa [hr,image_comp]

theorem targetEmbedding (e : Y → Z) (he : IsOpenEmbedding e) (f : X → Y) (x : X) :
    RelOpenAt (e ∘ f) x ↔ RelOpenAt f x := by
  have hr : range (e ∘ f) = e '' range f := by rw [range_comp]
  have hc : closure (range f) = e ⁻¹' closure (range (e ∘ f)) := by
    rw [hr, he.isEmbedding.closure_eq_preimage_closure_image]
  have hm : map e (𝓝[closure (range f)] f x) = 𝓝[closure (range (e ∘ f))] (e (f x)) := by
    rw [hc,he.map_nhdsWithin_preimage_eq]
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

omit [TopologicalSpace X] in
theorem targetClosure (e : Y → Z) (he : IsEmbedding e) (f : X → Y) :
    closure (range f) = e ⁻¹' closure (range (e ∘ f)) := by
  rw [range_comp,he.closure_eq_preimage_closure_image]

theorem passiveProduct (f : X → Y) (p : P) (x : X) :
    RelOpenAt (fun a : P × X => (a.1, f a.2)) (p,x) ↔ RelOpenAt f x := by
  let g : P × X → P × Y := fun a => (a.1,f a.2)
  have hr : range g = (univ : Set P) ×ˢ range f := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨mem_univ _,⟨a.2,rfl⟩⟩
    · rintro ⟨_,a,ha⟩
      exact ⟨(y.1,a),Prod.ext rfl ha⟩
  have hc : closure (range g) = (univ : Set P) ×ˢ closure (range f) := by
    rw [hr,closure_prod_eq,closure_univ]
  have himage (U : Set P) (V : Set X) : g '' (U ×ˢ V) = U ×ˢ (f '' V) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨ha.1,⟨a.2,ha.2,rfl⟩⟩
    · rintro ⟨hy,a,ha,hfa⟩
      exact ⟨(y.1,a),⟨hy,ha⟩,Prod.ext rfl hfa⟩
  change RelOpenAt g (p,x) ↔ RelOpenAt f x
  constructor
  · intro h V hV
    have hh := h (univ ×ˢ V) (prod_mem_nhds univ_mem hV)
    rw [himage,hc] at hh
    obtain ⟨u,hu,v,hv,hs⟩ := mem_nhdsWithin_prod_iff.mp hh
    have hp : p ∈ u := mem_of_mem_nhds (by simpa using hu)
    exact mem_of_superset hv (fun y hy => (hs (show (p,y) ∈ u ×ˢ v from ⟨hp,hy⟩)).2)
  · intro h U hU
    obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp hU
    have hh : u ×ˢ (f '' v) ∈ 𝓝[(univ : Set P) ×ˢ closure (range f)] (p,f x) :=
      mem_nhdsWithin_prod_iff.mpr ⟨u,by simpa using hu,f '' v,h v hv,subset_rfl⟩
    rw [← himage,← hc] at hh
    exact mem_of_superset hh (image_mono hs)

theorem passiveProjection (f : X → Y) (q : Q) (x : X) :
    RelOpenAt (fun a : X × Q => f a.1) (x,q) ↔ RelOpenAt f x := by
  let g : X × Q → Y := fun a => f a.1
  have hr : range g = range f := by
    ext y; constructor
    · rintro ⟨a,rfl⟩; exact ⟨a.1,rfl⟩
    · rintro ⟨a,rfl⟩; exact ⟨(a,q),rfl⟩
  change RelOpenAt g (x,q) ↔ RelOpenAt f x
  constructor
  · intro h U hU
    have hh := h (U ×ˢ univ) (prod_mem_nhds hU univ_mem)
    rw [hr] at hh
    exact mem_of_superset hh (by rintro _ ⟨a,ha,rfl⟩; exact ⟨a.1,ha.1,rfl⟩)
  · intro h U hU
    obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp hU
    have hvq : q ∈ v := mem_of_mem_nhds hv
    rw [hr]
    exact mem_of_superset (h u hu) (by rintro _ ⟨a,ha,rfl⟩; exact ⟨(a,q),hs ⟨ha,hvq⟩,rfl⟩)

#print axioms sourceHomeo
#print axioms targetEmbedding
#print axioms targetClosure
#print axioms passiveProduct
#print axioms passiveProjection
end MF01.Transport
