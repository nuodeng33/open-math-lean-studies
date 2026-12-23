module

public import StructureCompetition.Intrinsic.OpenProper

/-! A proper open semialgebraic presentation preserves all distinct stable outputs and menu errors. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

lemma same_family {α β : Type} [Nonempty α] [Nonempty β]
    {A : α → Set X} {B : β → Set X} (ne₁ : ∀ i, (A i).Nonempty)
    (ne₂ : ∀ i, (B i).Nonempty) (h : range A = range B)
    {K : Set X} (hk : IsCompact K) (hn : K.Nonempty) :
    (∀ j ≥ 1, W A K j = W B K j) ∧ W_inf A K = W_inf B K := by
  apply W_eq_of_mutual_domination A B hk hn ne₁ ne₂
  · intro i
    obtain ⟨j,hj⟩ := h.subset (mem_range_self i)
    exact ⟨j,by rw [closedAttainable,closedAttainable,hj]⟩
  intro i
  obtain ⟨j,hj⟩ := h.symm.subset (mem_range_self i)
  exact ⟨j,by rw [closedAttainable,closedAttainable,hj]⟩

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {e : P → E} {g : P → Y}

theorem stable_outputs (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e g))
    (hq : Presents e q) (ho : IsOpenMap q) (hp : IsProperMap q) :
    range (fun a => (g ∘ q) '' stableComponentSet (g ∘ q) a) =
      range (fun b => g '' stableComponentSet g b) := by
  obtain ⟨hc,hs,_,a,ha,hd⟩ := hq
  let := stable_local ha (diagram_comp he.injective hg hd)
  have eq := full_image (stableCore_comp_open_surj g hc ho hs) ho hp hs
  have out := congrArg (Set.image (Set.image g)) eq
  simp only [← Set.range_comp,Function.comp_def] at out
  simp only [Set.image_comp]
  exact out

theorem stable_menu_open_proper [Nonempty P] (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e g))
    (hc : Continuous g) (hq : Presents e q) (ho : IsOpenMap q) (hp : IsProperMap q)
    {K : Set Y} (hk : IsCompact K) (hn : K.Nonempty) :
    (∀ j ≥ 1, W_M (g ∘ q) K j = W_M g K j) ∧
      W_inf_M (g ∘ q) K = W_inf_M g K := by
  have eq := stable_outputs he hg hq ho hp
  obtain ⟨cq,sq,_,a,ha,hd⟩ := hq
  let := stable_nonempty he hc hg
  have : Nonempty Q := ⟨(sq (Classical.arbitrary P)).choose⟩
  let := stable_nonempty ha (hc.comp cq) (diagram_comp he.injective hg hd)
  exact same_family (fun i => (stableComponentSet_nonempty (g ∘ q) i).image _)
    (fun j => (stableComponentSet_nonempty g j).image _) eq hk hn

end Presentations

end
end StructureCompetition.Intrinsic
