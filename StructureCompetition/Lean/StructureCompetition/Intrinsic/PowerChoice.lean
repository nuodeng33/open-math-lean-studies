module

public import StructureCompetition.Intrinsic.EmptyInterior
public import Mathlib.Topology.Connected.Clopen

/-! Replacing an iterated small-argument assertion by one uniform power. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry
variable {N : ℕ}

def pair (s t : ℝ) : Chain 2 := fun i => if i = 0 then s else t

lemma continuous_pair (s : ℝ) : Continuous (pair s) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · simp only [pair,ite_eq_left hi]
    exact continuous_const
  simp only [pair,ite_eq_right hi]
  exact continuous_id

lemma rapid_pair {s t : ℝ} (hs : 0 < s) (h : s ≤ 1) (ht : t ∈ Ioc 0 (s^N)) :
    Rapid N (pair s t) := by
  constructor
  · intro i
    unfold pair
    split
    · exact ⟨hs,h⟩
    exact ⟨ht.1,ht.2.trans (pow_le_one₀ hs.le h)⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact ht.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : E × ℝ × ℝ → Prop}

theorem vertical (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ u ∈ Ioc 0 (s^N), ∀ v ∈ Ioc 0 (s^N), P (p,s,u) ↔ P (p,s,v) := by
  have h' : Semi (fun z : E × Chain 2 => P (z.1,z.2 0,z.2 1)) :=
    h.preimage (PMap.linear
      (show E × Chain 2 →ₗ[ℝ] E × ℝ × ℝ from
        { toFun := fun z => (z.1,z.2 0,z.2 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }))
  obtain ⟨N,hN,hn⟩ := regular_chains h'
  refine ⟨N,hN,fun p => ?_⟩
  obtain ⟨δ,hδ,hr⟩ := hn p
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs hsmall h1 u hu v hv
  refine isPreconnected_Ioc.induction₂ (fun x y => P (p,s,x) ↔ P (p,s,y))
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hu hv
  intro t ht
  have e := hr (pair s t) hsmall (rapid_pair hs (le_of_lt h1) ht)
  exact ((continuous_pair s).continuousAt.eventually e).filter_mono nhdsWithin_le_nhds

theorem uniform_choice (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, (∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), P (p,s,t)) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t ∈ Ioc 0 (s^N), P (p,s,t) := by
  obtain ⟨N,hN,hv⟩ := vertical h
  refine ⟨N,hN,fun p he => ?_⟩
  filter_upwards [self_mem_nhdsWithin,hv p,he] with s hs hv' he' t ht
  have small : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc 0 (s^N) :=
    Ioc_mem_nhdsGT (pow_pos hs N)
  obtain ⟨u,hu,hP⟩ := (small.and he').exists
  exact (hv' u hu t ht).mp hP

end PowerEstimate

end
end StructureCompetition.Intrinsic
