module

public import StructureCompetition.Intrinsic.BoundedEmbed

/-! Bounded marked charts suffice for unbounded embedded parameters and arbitrary marked subsets. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Reduction
open RealProjection SemiGeometry Metric Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [TopologicalSpace P] {e : P → E} {M R : Set P}

omit [TopologicalSpace P] in
lemma bounded_image (h : Semi (fun x => x ∈ e '' M)) :
    Semi (fun z => z ∈ (bounded ∘ e) '' M) := by
  have hx : PMap (fun z : Model (finrank ℝ E) × E => z.2) := PMap.snd
  have s := (h.preimage hx).and (semi_bounded.preimage (hx.prod PMap.fst))
  rw [Set.image_comp]
  exact s.exists_vector


omit [TopologicalSpace P] in
lemma graph_back {V : Type} [Fintype V] {b : P → (V → ℝ)}
    (h : Semi (fun z => z ∈ Diagram (bounded ∘ e) b)) :
    Semi (fun z => z ∈ Diagram e b) := by
  let W := ((V → ℝ) × E) × Model (finrank ℝ E)
  have hx : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  have hy : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have hz : PMap (fun z : W => z.2) := PMap.snd
  refine ((semi_bounded.preimage (hx.prod hz)).and
    (h.preimage (hy.prod hz))).exists_vector.congr ?_
  rintro ⟨y,x⟩
  constructor
  · rintro ⟨u,hu,p,he⟩
    obtain ⟨hy',hz'⟩ := Prod.mk.inj he
    exact ⟨p,Prod.ext hy' (bounded_embed.injective (hz'.trans hu.symm))⟩
  rintro ⟨p,hp'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
  exact ⟨_,rfl,p,rfl⟩

theorem balanced_of_bounded (he : IsEmbedding e)
    (hp : Semi (fun x => x ∈ Set.range e)) (hm : Semi (fun x => x ∈ e '' M))
    (hr : Semi (fun x => x ∈ e '' R))
    (bounded_case : ∀ {a : P → Model (finrank ℝ E)}, IsEmbedding a →
      Semi (fun x => x ∈ range a) → Semi (fun x => x ∈ a '' M) →
      Semi (fun x => x ∈ a '' R) → Bornology.IsBounded (range a) →
      ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V), Nonempty (BalancedChart a M R V)) :
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V), Nonempty (BalancedChart e M R V) := by
  have hp' : Semi (fun x => x ∈ range (bounded ∘ e)) := by
    rw [← image_univ]
    exact bounded_image (by rwa [image_univ])
  obtain ⟨V,_,_,⟨d⟩⟩ := bounded_case (bounded_embed.comp he) hp'
    (bounded_image hm) (bounded_image hr) (bounded_range e)
  exact ⟨V,inferInstance,inferInstance,⟨⟨d.b,d.embedding,graph_back d.graph,
    d.K,d.closed,d.definable,d.simplex,d.chain,d.faces,d.source,d.good,d.robust,
    d.source_eq,d.good_eq,d.robust_eq⟩⟩⟩

end Reduction

end
end StructureCompetition.Intrinsic
