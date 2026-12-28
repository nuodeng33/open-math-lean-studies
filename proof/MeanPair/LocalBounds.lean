module

public import MeanPair.SmoothRows
public import Mathlib.Topology.MetricSpace.Thickening

/-! MEAN-PAIR. Lipschitz control simultaneously across the two residual loci, including their intersections. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric NNReal
noncomputable section

variable {z : Grid} {K : Set Grid}

lemma cost_nonneg (x : Grid) : 0 ≤ cost x := by unfold cost;positivity

lemma cost_zero (x : Grid) :
    cost x = 0 ↔ rRow x = 0 ∨ bRow x = 0 ∧ cRow x = 0 := by
  rw [le_antisymm_iff, and_iff_left (cost_nonneg x),cost,min_le_iff,max_le_iff]
  simp [abs_nonpos_iff]

lemma row_Lip (hK : IsCompact K) (hs : ∀ z ∈ K, Regular z)
    {g : Grid → ℝ} (hh : ∀ z, Regular z → ContDiffAt ℝ 1 g z) :
    ∃ L, LipschitzOnWith L g K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨l,T,ht,hl⟩ := (hh _ (hs x hx)).exists_lipschitzOnWith
  exact ⟨l,T,mem_nhdsWithin_of_mem_nhds ht,hl⟩

lemma near_bound (hK : IsCompact K) (hs : ∀ z ∈ K, Regular z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, cost y = 0 → cost x ≤ L*dist x y := by
  obtain ⟨l,hl⟩ := row_Lip (g := rRow) hK hs (fun _ h => (regular_rows h).1)
  obtain ⟨u,hu⟩ := row_Lip (g := bRow) hK hs (fun _ h => (regular_rows h).2.1)
  obtain ⟨v,hv⟩ := row_Lip (g := cRow) hK hs (fun _ h => (regular_rows h).2.2)
  let L : ℝ := l + u + v
  refine ⟨L,by unfold L;positivity,?_⟩
  intro x hx y hy hc
  have bound {g : Grid → ℝ} {a : ℝ≥0} (ha : LipschitzOnWith a g K)
      (he : g y = 0) (hlo : (a:ℝ) ≤ L) : |g x| ≤ L * dist x y := by
    have hh := ha.dist_le_mul x hx y hy
    rw [Real.dist_eq,he,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hlo dist_nonneg)
  rcases (cost_zero _).mp hc with h|⟨h,h'⟩
  · exact min_le_of_left_le (bound hl h (by unfold L;linarith [u.coe_nonneg,v.coe_nonneg]))
  exact min_le_of_right_le (max_le (bound hu h (by unfold L;linarith [l.coe_nonneg,v.coe_nonneg]))
    (bound hv h' (by unfold L;linarith [l.coe_nonneg,u.coe_nonneg])))

end
end MultiplicationBudget.MeanPair
