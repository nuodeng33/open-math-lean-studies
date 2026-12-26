import Component
open Set Filter Topology
namespace MF01.General
variable {P Y : Type*} [TopologicalSpace P] [MetricSpace Y]

theorem section_on_closure (f : P → Y) (hf : Continuous f) (s : Y → P)
    {U : Set Y} (hU : IsOpen U) (hs : ContinuousOn s U)
    (hr : ∀ y ∈ U ∩ range f, f (s y) = y) :
    ∀ y ∈ U ∩ outputClosure f, f (s y) = y := by
  intro y hy
  have hc := hf.continuousAt.comp (hs.continuousAt (hU.mem_nhds hy.1))
  by_contra hne
  have hE : {x : Y | f (s x) ≠ x} ∈ 𝓝 y :=
    (hc.prodMk continuousAt_id).preimage_mem_nhds (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
  obtain ⟨x,hx⟩ := mem_closure_iff_nhds.mp hy.2 (U ∩ {x | f (s x) ≠ x})
    (inter_mem (hU.mem_nhds hy.1) hE)
  exact hx.1.2 (hr x ⟨hx.1.1,hx.2⟩)

theorem openLocus_of_local_section (f : P → Y) (hf : Continuous f) (a : P)
    (s : Y → P) {U : Set Y} (hU : IsOpen U) (ha : f a ∈ U)
    (hs : ContinuousOn s U) (hbase : s (f a) = a)
    (hr : ∀ y ∈ U ∩ range f, f (s y) = y) : a ∈ openLocus f := by
  intro W hW
  have hW' : s ⁻¹' W ∈ 𝓝 (f a) := (hs.continuousAt (hU.mem_nhds ha)).preimage_mem_nhds (by rw [hbase]; exact hW)
  refine ⟨U ∩ s ⁻¹' W, inter_mem (hU.mem_nhds ha) hW', ?_⟩
  intro y hy
  exact ⟨s y,hy.1.2,section_on_closure f hf s hU hs hr y ⟨hy.1.1,hy.2⟩⟩

theorem robust_of_local_sections (f : P → Y) (hf : Continuous f) {G : Set P}
    (hG : IsOpen G) (h : ∀ a ∈ G, ∃ (s : Y → P) (U : Set Y),
      IsOpen U ∧ f a ∈ U ∧ ContinuousOn s U ∧ s (f a) = a ∧
      (∀ y ∈ U ∩ range f, f (s y)=y)) : G ⊆ robustLocus f := by
  apply interior_maximal _ hG
  intro a ha
  obtain ⟨s,U,hu,hau,hs,hbase,hr⟩ := h a ha
  exact openLocus_of_local_section f hf a s hu hau hs hbase hr

#print axioms section_on_closure
#print axioms robust_of_local_sections
end MF01.General
