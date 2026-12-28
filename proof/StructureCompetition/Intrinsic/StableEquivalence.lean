module

public import StructureCompetition.Intrinsic.SectionEquivalence

/-! The proper minimizer retains the stable core up to semialgebraic homotopy without local closedness. -/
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
open Geometric

def EquivOver (e : P → E) (c : HeightRule P ι) (k : ℕ) (M R : Set P)
    (A : Set (c.space k)) :=
  ∃ w : Region e c k M R A,
    Geometric.Equivalence (upstairs e c k A) (downstairs e M) w.project

lemma Realizes.full {r : HeightRule E ι} [Finite ι] (he : IsEmbedding e) (hr : Definable r)
    (hs : Semi (fun x => x ∈ e '' M)) {c : HeightRule P ι} (eq : c = restrict r he.continuous)
    (k : ℕ) : EquivOver e c k M M (c.project k ⁻¹' M) := by
  have w : Region e c k M M (c.project k ⁻¹' M) :=
    region_of_rule he hr eq hs hs fun _ => ⟨fun h => ⟨h,Or.inr h⟩,fun h => h.1⟩
  exact ⟨w,w.full_equivalence⟩

theorem stable_equivalence (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, AttainsProper e f c k ∧ Minimizes e f (c.project k) ∧
        EquivOver e c k (stableCore f) (stableCore f) (stableCore (f ∘ c.project k)) := by
  have hs := stable_semi he hg
  obtain ⟨j,_,r,hr,eq⟩ := height_presentation hs
  have hp : ∀ x ∈ stableCore f, ∀ U ∈ 𝓝 x,
      f '' (U ∩ stableCore f) ∈ 𝓝[closure (range f)] (f x) :=
    fun x hx => ((mem_glaeserStep_iff f (stableCore f) x).mp
      ((glaeserStep_stableCore f).symm ▸ hx)).2
  obtain ⟨N,hN,h⟩ := realize_by_rule he hr eq hg hs (semi_target e f hg)
    isClosed_closure hc.continuousOn (fun _ _ => subset_closure (mem_range_self _)) hp
  refine ⟨j,inferInstance,restrict r he.continuous,N,hN,fun k hk => ?_⟩
  have a := (h k hk).attains
  refine ⟨a,a.minimum he hg hc,?_⟩
  rw [a.core]
  exact Realizes.full he hr hs rfl k

end
end StructureCompetition.Intrinsic
