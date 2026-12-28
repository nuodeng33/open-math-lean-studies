module

public import StructureCompetition.PencilSelection.TwoRules

/-!
# A finite cover by smaller closed projective arcs

PENCIL-SELECTION.md §3. Both real charts use the compact
parameter interval [-1,1]. Each selected closed interval sits
inside a concentric open interval of twice its radius on which
a single bounded analytic rule applies.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def arcPoint (j : Bool) (t : ℝ) : Pair := if j then (1,t) else (t,1)

theorem arcPoint_ne (j : Bool) (t : ℝ) : arcPoint j t ≠ 0 := by
  cases j
  · exact fun e => one_ne_zero (congrArg Prod.snd e)
  exact fun e => one_ne_zero (congrArg Prod.fst e)

theorem arcPoint_analytic (j : Bool) (t : ℝ) : ContDiffAt ℝ ω (arcPoint j) t := by
  cases j
  · exact contDiffAt_id.prodMk contDiffAt_const
  exact contDiffAt_const.prodMk contDiffAt_id

theorem arcPoint_cover {v : Pair} (hv : v ≠ 0) :
    ∃ (j : Bool) (t k : ℝ), |t| ≤ 1 ∧ k ≠ 0 ∧ v = k • arcPoint j t := by
  rcases le_total |v.2| |v.1| with h|h
  · have hn : v.1 ≠ 0 := by
      intro he
      rw [he,abs_zero] at h
      exact hv (Prod.ext he (abs_nonpos_iff.mp h))
    refine ⟨true,v.2/v.1,v.1,?_,hn,?_⟩
    · rw [abs_div,div_le_iff₀ (abs_pos.mpr hn),one_mul]
      exact h
    exact Prod.ext (mul_one _).symm (mul_div_cancel₀ _ hn).symm
  have hn : v.2 ≠ 0 := by
    intro he
    rw [he,abs_zero] at h
    exact hv (Prod.ext (abs_nonpos_iff.mp h) he)
  refine ⟨false,v.1/v.2,v.2,?_,hn,?_⟩
  · rw [abs_div,div_le_iff₀ (abs_pos.mpr hn),one_mul]
    exact h
  exact Prod.ext (mul_div_cancel₀ _ hn).symm (mul_one _).symm

theorem compact_arcs (U : Bool → Set Pair) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ v : Pair, v ≠ 0 → ∃ i, v ∈ U i) (j : Bool) :
    ∃ (T : Finset ℝ) (r : ℝ → ℝ) (i : ℝ → Bool),
      (∀ c, 0 < r c ∧ ∀ s, |s-c| < 2*r c → arcPoint j s ∈ U (i c)) ∧
      (∀ t, |t| ≤ 1 → ∃ c ∈ T, |t-c| ≤ r c) := by
  have hs (t : ℝ) : ∃ (r : ℝ) (i : Bool),
      0 < r ∧ ∀ s, |s-t| < 2*r → arcPoint j s ∈ U i := by
    obtain ⟨i,hi⟩ := hc _ (arcPoint_ne j t)
    have h := (arcPoint_analytic j t).continuousAt.preimage_mem_nhds ((ho i).mem_nhds hi)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨ε/2,i,half_pos hε,fun s hst => he ?_⟩
    rw [Metric.mem_ball,Real.dist_eq]
    linarith
  choose r i hr hi using hs
  have hu : Set.Icc (-1:ℝ) 1 ⊆ ⋃ t, Metric.ball t (r t) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t,Metric.mem_ball_self (hr t)⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hu
  refine ⟨T,r,i,fun c => ⟨hr c,hi c⟩,fun t ht => ?_⟩
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (hT (abs_le.mp ht))
  obtain ⟨hm,hv⟩ := Set.mem_iUnion.mp hc
  rw [Metric.mem_ball,Real.dist_eq] at hv
  exact ⟨c,hm,hv.le⟩

end
end StructureCompetition.PencilSelection
