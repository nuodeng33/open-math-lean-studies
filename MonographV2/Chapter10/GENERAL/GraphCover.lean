import RegularCollinearity
namespace MF01.General
open Set Filter
open scoped Topology
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- IFT charts preserving the free parameters literally, not merely abstract
smooth images. This lets two independent equations share earlier flags. -/
theorem regular_graph_cover {f : E × G → G} {y : G} (hf : ContDiff ℝ 1 f) :
    ∃ (ψ : ℕ → E → G) (s : ℕ → Set E), (∀ i, DifferentiableOn ℝ (ψ i) (s i)) ∧
      regularLevel f y ⊆ ⋃ i, (fun x => (x,ψ i x)) '' (s i) := by
  classical
  let Z := regularLevel f y
  rcases Z.eq_empty_or_nonempty with he | hn
  · refine ⟨fun _ _ => 0,fun _ => ∅, fun _ => differentiableOn_empty,?_⟩
    change Z ⊆ _
    rw [he]
    exact empty_subset _
  let _ : Nonempty Z := hn.to_subtype
  have H (p : Z) : ∃ V ∈ 𝓝 p.1, ∃ (ψ : E → G) (s : Set E),
      DifferentiableOn ℝ ψ s ∧ Z ∩ V ⊆ (fun x => (x,ψ x)) '' s := by
    have hc : ContDiffAt ℝ 1 f p.1 := hf.contDiffAt
    have hp : p.1 ∈ regularLevel f y := p.2
    let g := hc.implicitFunction one_ne_zero hp.2
    have hg : ContDiffAt ℝ 1 g p.1.1 := hc.contDiffAt_implicitFunction one_ne_zero hp.2
    let s : Set E := {x | ContDiffAt ℝ 1 g x}
    have hs : s ∈ 𝓝 p.1.1 := hg.eventually (by simp)
    let V : Set (E × G) := Prod.fst ⁻¹' s ∩ {v | f v = f p.1 ↔ g v.1 = v.2}
    have hV : V ∈ 𝓝 p.1 := inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hs)
      (hc.eventually_apply_eq_iff_implicitFunction one_ne_zero hp.2)
    refine ⟨V,hV,g,s,?_,?_⟩
    · intro x hx
      exact ((show ContDiffAt ℝ 1 g x from hx).differentiableAt one_ne_zero).differentiableWithinAt
    · rintro v ⟨hv,hvV⟩
      have heq : g v.1 = v.2 := hvV.2.mp (hv.1.trans hp.1.symm)
      exact ⟨v.1,hvV.1,Prod.ext rfl heq⟩
  choose V hV ψ s hψ hcover using H
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof Z).indexed_countable_subcover
    (fun p : Z => interior (V p)) (fun _ => isOpen_interior) (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨p,hp⟩)⟩)
  refine ⟨ψ ∘ i, s ∘ i, fun j => hψ (i j),?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hi hp)
  exact mem_iUnion.mpr ⟨j,hcover (i j) ⟨hp,interior_subset hj⟩⟩

#print axioms regular_graph_cover
end
end MF01.General
