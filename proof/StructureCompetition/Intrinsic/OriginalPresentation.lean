module

public import StructureCompetition.Intrinsic.OriginalCoordinates

/-! Transport the proper presentation from barycentric to original parameter coordinates. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace BalancedChart
open Marked RealProjection SemiGeometry Geometric
open scoped Classical
variable {P E V : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype V] [PartialOrder V] {e : P → E} {M R : Set P} (d : BalancedChart e M R V)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ E]
  {f : P → Y} {Q : Type} [TopologicalSpace Q] {q : Q → P}

lemma graph_forward (he : IsEmbedding e) (hf : Semi (fun z => z ∈ Diagram e f)) :
    Semi (fun z => z ∈ Diagram d.b f) := by
  let W := (Y × (V → ℝ)) × E
  have hy : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have hb : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  have hx : PMap (fun z : W => z.2) := PMap.snd
  refine ((hf.preimage (hy.prod hx)).and (d.graph.preimage (hb.prod hx))).exists_vector.congr ?_
  intro z
  constructor
  · rintro ⟨x,⟨u,hu⟩,v,hv⟩
    obtain ⟨hy',hu'⟩ := Prod.mk.inj hu
    obtain ⟨hb',hv'⟩ := Prod.mk.inj hv
    have eq := he.injective (hu'.trans hv'.symm)
    exact ⟨u,Prod.ext hy' ((congrArg d.b eq).trans hb')⟩
  rintro ⟨u,rfl⟩
  exact ⟨e u,⟨u,rfl⟩,u,rfl⟩

lemma marked_image (he : IsEmbedding e) {S : Set P} (hs : Semi (fun x => x ∈ e '' S)) :
    Semi (fun x => x ∈ d.b '' S) := by
  rw [← restricted_image e d.b S]
  exact (semi_restricted he d.graph hs).project_fst

omit [FiniteDimensional ℝ E] in
lemma reversed : Semi (fun z => z ∈ Diagram d.b e) := by
  refine (d.graph.preimage (PMap.snd.prod PMap.fst)).congr ?_
  intro z
  exact ⟨fun ⟨x,hx⟩ => ⟨x,Prod.ext (Prod.mk.inj hx).2 (Prod.mk.inj hx).1⟩,
    fun ⟨x,hx⟩ => ⟨x,Prod.ext (Prod.mk.inj hx).2 (Prod.mk.inj hx).1⟩⟩

omit [FiniteDimensional ℝ E] in
lemma present_back (h : Presents d.b q) : Presents e q := by
  obtain ⟨hc,hs,n,a,ha,hg⟩ := h
  exact ⟨hc,hs,n,a,ha,diagram_comp d.embedding.injective d.reversed hg⟩

variable {ι : Type} {c : HeightRule P ι} {k : ℕ} {L : Set Y}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ Y] in
lemma original_model (h : Realizes d.b f M L c k) : Realizes e f M L c k :=
  ⟨h.exponent,h.domain,h.closed,d.present_back h.presentation,h.proper,h.section_continuous,
    h.section_id,h.connected,h.intervals,h.collapse,h.positive,h.image,h.active,
    h.open_output,h.components⟩

end BalancedChart

end
end StructureCompetition.Intrinsic
