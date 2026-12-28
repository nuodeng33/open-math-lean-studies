module

public import StructureCompetition.Intrinsic.PowerGraph
public import StructureCompetition.Intrinsic.DistanceGap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common exponents for the two graph estimates and a uniform choice of a root. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem horizontal {P : E × ℝ × ℝ → Prop} (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, (∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), P (p,s,t)) →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s > (0:ℝ), s^N = t ∧ P (p,s,t) := by
  obtain ⟨N,hN,hn⟩ := uniform_choice h
  refine ⟨N,hN,fun p he => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hn p he)
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hδ N)] with t ht
  let s := t ^ (N⁻¹ : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos ht.1 _
  have eq : s^N = t := Real.rpow_inv_natCast_pow ht.1.le hN.ne'
  have le : s < δ := lt_of_pow_lt_pow_left₀ N hδ.le (eq.trans_lt ht.2)
  exact ⟨s,hs,eq,hd (show s ∈ Ioo 0 δ from ⟨hs,le⟩) t ⟨ht.1,eq.ge⟩⟩

theorem graph_estimates {f : E → ℝ → ℝ} (h : Semi (ChartGraph f)) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E,
      ((∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f p s) → ∀ᶠ s in 𝓝[>] (0:ℝ), s^N < f p s) ∧
      (Tendsto (f p) (𝓝[>] 0) (𝓝 0) → ∀ᶠ s in 𝓝[>] (0:ℝ),
        f p s ∈ Icc (0:ℝ) 1 → f p s ^ N < s) := by
  obtain ⟨A,hA,ha⟩ := lower_graph h
  obtain ⟨B,_,hb⟩ := upper_graph h
  refine ⟨max A B,hA.trans_le (le_max_left _ _),fun p => ⟨?_,?_⟩⟩
  · intro hp
    filter_upwards [hp,ha p,Ioo_mem_nhdsGT zero_lt_one] with s hs h1 h2
    exact (pow_le_pow_of_le_one h2.1.le h2.2.le (le_max_left _ _)).trans_lt (h1 hs)
  intro hp
  filter_upwards [hb p hp] with s hs hi
  exact (pow_le_pow_of_le_one hi.1 hi.2 (le_max_right _ _)).trans_lt (hs hi.1)

end PowerEstimate

end
end StructureCompetition.Intrinsic
