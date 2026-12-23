module

public import StructureCompetition.Intrinsic.ProperLifts

/-! A single proper semialgebraic projection attains both menu minima with exact component images. -/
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

structure AttainsProper (e : P → E) (f : P → Y) (c : HeightRule P ι) (k : ℕ) : Prop where
  model : Realizes e f (stableCore f) (closure (range f)) c k
  robust : robustLocus (f ∘ c.project k) = c.positive k ∪ c.base k '' robustLocus f
  core : stableCore (f ∘ c.project k) = c.project k ⁻¹' stableCore f
  image : c.project k '' robustLocus (f ∘ c.project k) = stableCore f
  robust_parts : Contact.Matches (c.project k) (robustLocus (f ∘ c.project k)) (stableCore f)
  stable_parts : Contact.Matches (c.project k) (stableCore (f ∘ c.project k)) (stableCore f)
  all_menus : Contact.Simultaneous (c.project k) f

variable [Finite ι]

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] in
theorem Realizes.attains {c : HeightRule P ι} {k : ℕ}
    (h : Realizes e f (stableCore f) (closure (range f)) c k) : AttainsProper e f c k := by
  have lo := c.positive_robust k h.active
  have eq := c.core_eq k h.active h.domain
  have hi := (robustLocus_subset_stableCore (f ∘ c.project k)).trans eq.subset
  have r := h.components _ lo hi
  have s := h.components _ (lo.trans (robustLocus_subset_stableCore _)) eq.subset
  exact ⟨h,c.robust_eq k h.active,eq,c.robust_image k h.exponent h.active h.domain,r,s,
    Contact.menus_of_matches r s⟩

theorem proper_minimum (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, AttainsProper e f c k := by
  have push : ∀ x ∈ stableCore f, ∀ U ∈ 𝓝 x,
      f '' (U ∩ stableCore f) ∈ 𝓝[closure (range f)] (f x) :=
    fun x hx => ((mem_glaeserStep_iff f (stableCore f) x).mp
      ((glaeserStep_stableCore f).symm ▸ hx)).2
  obtain ⟨j,_,c,N,hN,h⟩ := proper_realization he hg (stable_semi he hg)
    (semi_target e f hg) isClosed_closure hc.continuousOn
    (fun _ _ => subset_closure (mem_range_self _)) push
  exact ⟨j,inferInstance,c,N,hN,fun k hk => (h k hk).attains⟩

end
end StructureCompetition.Intrinsic
