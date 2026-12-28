module

public import StructureCompetition.Intrinsic.PowerChoice

/-! Lower and upper estimates for a family of functions on the open unit interval. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ → ℝ}

def ChartGraph (f : E → ℝ → ℝ) (z : E × ℝ × ℝ) :=
  z.2.1 ∈ Ioo (0:ℝ) 1 ∧ f z.1 z.2.1 = z.2.2

theorem lower_graph (h : Semi (ChartGraph f)) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 < f p s → s^N < f p s := by
  obtain ⟨N,hN,hn⟩ := uniform_choice h.neg
  refine ⟨N,hN,fun p => ?_⟩
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ¬ChartGraph f (p,s,t) := by
    refine Eventually.of_forall fun s => ?_
    by_cases hp : 0 < f p s
    · filter_upwards [Ioo_mem_nhdsGT hp] with t ht he
      exact ht.2.ne he.2.symm
    filter_upwards [self_mem_nhdsWithin] with t ht he
    exact hp (he.2.symm ▸ (show 0 < t from ht))
  filter_upwards [hn p small,Ioo_mem_nhdsGT zero_lt_one] with s hs hi hp
  exact lt_of_not_ge fun le => hs _ ⟨hp,le⟩ ⟨hi,rfl⟩

theorem upper_graph (h : Semi (ChartGraph f)) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, Tendsto (f p) (𝓝[>] 0) (𝓝 0) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ f p s → f p s ^ N < s := by
  have hs : Semi (fun z : E × ℝ × ℝ => ¬ ChartGraph f (z.1,z.2.2,z.2.1)) :=
    h.neg.preimage (PMap.fst.prod ((PMap.snd.comp PMap.snd).prod (PMap.fst.comp PMap.snd)))
  obtain ⟨N,hN,hn⟩ := uniform_choice hs
  refine ⟨N,hN,fun p hp => ?_⟩
  have small : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ¬ChartGraph f (p,t,u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [hp.eventually (gt_mem_nhds (show (0:ℝ) < u from hu))] with t ht he
    exact (ne_of_lt ht) he.2
  obtain ⟨δ,hδ,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hn p small)
  filter_upwards [hp.eventually (gt_mem_nhds hδ),Ioo_mem_nhdsGT zero_lt_one] with s he hi le
  rcases le.eq_or_lt with hz|pos
  · rw [← hz,zero_pow hN.ne']
    exact hi.1
  exact lt_of_not_ge fun ht => hg (show f p s ∈ Ioo 0 δ from ⟨pos,he⟩) s
    ⟨hi.1,ht⟩ ⟨hi,rfl⟩

end PowerEstimate

end
end StructureCompetition.Intrinsic
