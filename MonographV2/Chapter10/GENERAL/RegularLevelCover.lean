import ThinComplement
import Mathlib.Analysis.Calculus.ImplicitContDiff
namespace MF01.General
open Set Filter
open scoped Topology
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local smooth parametrizations of an arbitrary subset have a countable subcover. -/
theorem thin_of_local [SecondCountableTopology E] {Z : Set E}
    (h : ∀ p ∈ Z, ∃ V ∈ 𝓝 p, ∃ (g : F → E) (s : Set F),
      DifferentiableOn ℝ g s ∧ Z ∩ V ⊆ g '' s) :
    ∃ (g : ℕ → F → E) (s : ℕ → Set F), ThinCover g s Z := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | hn
  · exact ⟨fun _ _ => 0, fun _ => ∅, by simp [ThinCover]⟩
  let _ : Nonempty Z := hn.to_subtype
  have H (p : Z) := h p.1 p.2
  choose V hV g s hg hcover using H
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof Z).indexed_countable_subcover
    (fun p : Z => interior (V p)) (fun _ => isOpen_interior) (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨p,hp⟩)⟩)
  refine ⟨g ∘ i, s ∘ i, fun j => hg (i j), ?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hi hp)
  exact mem_iUnion.mpr ⟨j, hcover (i j) ⟨hp, interior_subset hj⟩⟩

def regularLevel (f : F × G → G) (y : G) : Set (F × G) :=
  {u | f u = y ∧ (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ F G).IsInvertible}

/-- The actual parametrization of an invertible-coordinate level set comes from the smooth IFT. -/
theorem regular_level_cover [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {f : F × G → G} {y : G} (hf : ContDiff ℝ 1 f) :
    ∃ (g : ℕ → F → F × G) (s : ℕ → Set F), ThinCover g s (regularLevel f y) := by
  apply thin_of_local
  intro p hp
  have hc : ContDiffAt ℝ 1 f p := hf.contDiffAt
  let g := hc.implicitFunction one_ne_zero hp.2
  have hg : ContDiffAt ℝ 1 g p.1 := hc.contDiffAt_implicitFunction one_ne_zero hp.2
  let s : Set F := {x | ContDiffAt ℝ 1 g x}
  have hs : s ∈ 𝓝 p.1 := hg.eventually (by simp)
  let V : Set (F × G) := Prod.fst ⁻¹' s ∩ {v | f v = f p ↔ g v.1 = v.2}
  have hV : V ∈ 𝓝 p := inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hs)
    (hc.eventually_apply_eq_iff_implicitFunction one_ne_zero hp.2)
  refine ⟨V,hV,fun x => (x,g x),s, differentiable_id.differentiableOn.prodMk ?_,?_⟩
  · intro x hx
    exact ((show ContDiffAt ℝ 1 g x from hx).differentiableAt one_ne_zero).differentiableWithinAt
  · rintro v ⟨hv,hvV⟩
    have heq : g v.1 = v.2 := hvV.2.mp (hv.1.trans hp.1.symm)
    exact ⟨v.1,hvV.1,Prod.ext rfl heq⟩

theorem thin_image {f : ℕ → F → E} {s : ℕ → Set F} {Z : Set E}
    {q : E → G} (hq : Differentiable ℝ q) (h : ThinCover f s Z) :
    ThinCover (fun i => q ∘ f i) s (q '' Z) := by
  constructor
  · intro i
    exact hq.differentiableOn.comp (h.1 i) (mapsTo_univ _ _)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp (h.2 hz)
    exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩

#print axioms thin_of_local
#print axioms regular_level_cover
#print axioms thin_image
end MF01.General
