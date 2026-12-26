module

public import MeanPair.LocalBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! MEAN-PAIR. A uniform constant also handles every far or lower-degree approximant. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

variable {K : Set Grid}

theorem uniform_bound (hK : IsCompact K) (hs : ∀ z ∈ K, Regular z) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ y : Grid, (Regular y → cost y = 0) →
      cost x ≤ L*dist x y := by
  obtain ⟨δ,pos,small⟩ := hK.exists_cthickening_subset_open regular_open
    (show K ⊆ {z | Regular z} from hs)
  obtain ⟨l,_,bound⟩ := near_bound (K := cthickening δ K) hK.cthickening small
  have cc : ContinuousOn cost K := fun x hx =>
    (regular_continuous (hs x hx)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn cc
  let L := max 1 (max l (B/δ))
  have posL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨L,posL,?_⟩
  intro x hx y hy
  by_cases hd : dist x y ≤ δ
  · have hx' := mem_cthickening_of_dist_le x x δ K hx (by rw [dist_self];exact pos.le)
    have hy' := mem_cthickening_of_dist_le y x δ K hx (by rw [dist_comm];exact hd)
    have h₁ : l ≤ L := le_trans (le_max_left ..) (le_max_right ..)
    exact (bound _ hx' _ hy' (hy (small hy'))).trans (mul_le_mul_of_nonneg_right h₁ dist_nonneg)
  have h₂ : B/δ ≤ L := le_trans (le_max_right ..) (le_max_right ..)
  have h₃ := hB x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg _)] at h₃
  exact h₃.trans (((div_le_iff₀ pos).mp h₂).trans
    (mul_le_mul_of_nonneg_left (le_of_not_ge hd) posL.le))

lemma lower_distance {J : Set Grid} (hne : J.Nonempty)
    (hz : ∀ y ∈ J, Regular y → cost y = 0)
    (hK : IsCompact K) (hs : ∀ z ∈ K, Regular z) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c*cost x ≤ infDist x J := by
  obtain ⟨L,hL,h⟩ := uniform_bound hK hs
  refine ⟨L⁻¹,inv_pos.mpr hL,?_⟩
  intro x hx
  exact (le_infDist hne).mpr fun y hy =>
    (inv_mul_le_iff₀ hL).mpr (h x hx y (hz y hy))

end
end MultiplicationBudget.MeanPair
