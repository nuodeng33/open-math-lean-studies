module

public import StructureCompetition.Intrinsic.Realizes

/-! An unconditional proper realization for every semialgebraic open restriction. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}

theorem realize_by_rule [Finite ι] (he : IsEmbedding e) {r : HeightRule E ι}
    (hr : Definable r) (eq : r.domain = e '' M)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hs : Semi (fun x => x ∈ e '' M))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hc : ContinuousOn f M) (hm : MapsTo f M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, Realizes e f M L (restrict r he.continuous) k := by
  obtain ⟨j,hj,hl⟩ := Lift.embedded_lifts he hr eq ht (semi_restricted he hg hs) hL hc hm hp
  obtain ⟨m,_,hd⟩ := Contact.matching_eventually hr he eq
  let c := restrict r he.continuous
  have ec : c.domain = M := restrict_domain he eq
  refine ⟨max j m,hj.trans_le (le_max_left _ _),fun k h => ?_⟩
  have hk := hj.trans_le ((le_max_left j m).trans h)
  have lift : c.Lifts k f L := c.lifts_mono j ((le_max_left _ _).trans h) hl
  refine ⟨hk,ec,c.closed k,proper_presents he (semi_parameter hg) hr k,c.proper k,
    c.continuous_base k,c.section_id k,c.connected_fiber k,fun x => ?_,⟨c.fiberwise k⟩,
    c.positive_open k,(c.positive_image k hk).trans ec,lift,
    fun _ hz _ hu => c.positive_push k lift hz hu,hd k ((le_max_right _ _).trans h)⟩
  rw [c.project_fiber]
  exact c.vertical_interval k x

theorem proper_realization (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hs : Semi (fun x => x ∈ e '' M))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hc : ContinuousOn f M) (hm : MapsTo f M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, Realizes e f M L c k := by
  obtain ⟨ι,_,r,hr,eq⟩ := height_presentation hs
  exact ⟨ι,inferInstance,restrict r he.continuous,realize_by_rule he hr eq hg hs ht hL hc hm hp⟩

end
end StructureCompetition.Intrinsic
