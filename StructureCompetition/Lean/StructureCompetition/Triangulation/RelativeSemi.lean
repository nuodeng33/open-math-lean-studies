module

public import StructureCompetition.Triangulation.RelativeLoci
public import StructureCompetition.Triangulation.ProperRealization

/-! The maximal open restriction and robust locus are semialgebraic for a fixed closed target. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open Intrinsic.Relative

variable {P E Y : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y} {L : Set Y}

omit [TopologicalSpace P] in
lemma semi_active (hg : Semi (fun z => z ∈ Diagram e f)) (ht : Semi (fun y => y ∈ L)) :
    Semi (fun x => x ∈ e '' activePart f L) := by
  have h : Semi (fun y => y ∈ L \ closure (range f)) := ht.and (semi_target e f hg).neg
  have graph : Semi (fun z : E × Y =>
      (z.2,z.1) ∈ Diagram e f ∧ z.2 ∉ closure (L \ closure (range f))) :=
    (hg.preimage (PMap.snd.prod PMap.fst)).and ((semi_closure h).neg.preimage PMap.snd)
  refine graph.exists_vector.congr ?_
  intro x
  constructor
  · rintro ⟨y,⟨p,he⟩,h⟩
    have e₁ := Prod.mk.inj he
    exact ⟨p,show f p ∉ _ by rw [e₁.1];exact h,e₁.2⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨f p,⟨p,rfl⟩,hp⟩

lemma relative_open_sets (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hc : Continuous f)
    (hm : MapsTo f univ L) :
    ∃ M : Set P, Largest f L M ∧ Semi (fun x => x ∈ e '' M) ∧
      Semi (fun x => x ∈ e '' Robust f L) := by
  have sub : closure (range f) ⊆ L := closure_minimal
    (by rintro _ ⟨p,rfl⟩;exact hm (mem_univ p)) hL
  refine ⟨_,largest_relative hc sub,?_,?_⟩
  · rw [image_inter he.injective]
    exact (stable_semi he hg).and (semi_active hg ht)
  rw [robust_relative hc sub,image_inter he.injective]
  exact (semi_robust he hg).and (semi_active hg ht)

end
end StructureCompetition.Triangulation
