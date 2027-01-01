module

public import LogRank.FacetFlow
public import LogRank.PaneScale

/-! Adaptive choices of the second direction, at all sufficiently large real scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e d g r : ℕ} {u : ℝ}
    {Q : Matrix Z (H × L) ℝ} {v : Y → H → ℝ}

open PaneFlow PaneScale

theorem tail_cube (hl : (K:ℝ)^2000 ≤ u) (hh : u ≤ 2 * (K:ℝ)^2000) :
    exp (-(K:ℝ)^6000) ≤ exp (-(u^3/8)) := by
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
  have h3 := pow_le_pow_left₀ (le_trans (by positivity) hl) hh 3
  rw [mul_pow,← pow_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem transfer_tail {f : Y → ℝ} (hk : 0 < K) (hl : (K:ℝ)^2000 ≤ u)
    (h : (∑ i ∈ U, if 4/u^2 < f i then (1:ℝ) else 0) ≤ (U.card:ℝ) * exp (-u^100)) :
    (∑ i ∈ U, if 4/(K:ℝ)^4000 < f i then (1:ℝ) else 0) ≤
      (U.card:ℝ) * exp (-(K:ℝ)^200000) := by
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (input_tail hl) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro i _
  split
  · next h => rw [ite_eq_left (lt_of_le_of_lt (input_bound hk hl) h)]
  · split <;> norm_num

theorem uniform (hd : 1000000 ≤ d) (hN : threshold d ≤ u)
    (hr : log ((r:ℝ) + 1) ≤ coeff d * (log u)^2)
    (hu : U.Nonempty) (hH : Fintype.card H ≤ r) (hL : Fintype.card L ≤ r)
    (hZ : Fintype.card Z ≤ r) (hq : Contractive Q) (hv : ∀ i ∈ U, v i ⬝ᵥ v i ≤ 1)
    (h : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if 4/u^2 < test Q (tens (v i) w) then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-u^100)) :
    (∑ i ∈ U, if ∃ w : L → ℝ, w ⬝ᵥ w = 1 ∧
      (2/u^((3:ℝ)/5))^2 < test Q (tens (v i) w) then (1:ℝ) else 0)
        < (U.card:ℝ) * exp (-(u^3/8)) := by
  obtain ⟨e,g,K,hb,hk,he,hr',hl,hh⟩ := PaneScale.scale hd hN hr
  have hs := directional hk he hb hu (hH.trans hr') (hL.trans hr') (hZ.trans hr') hq hv
    (fun w hw => transfer_tail hb.pos hl (h w hw))
  apply lt_of_le_of_lt _ (hs.trans_le (mul_le_mul_of_nonneg_left (tail_cube hl hh) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro i _
  split
  · next hw =>
      obtain ⟨w,hw,hv⟩ := hw
      rw [ite_eq_left (show Bad K Q (v i) from ⟨w,hw,(output_square hb.pos hl hh).trans_lt hv⟩)]
  · split <;> norm_num

end LogRank.FacetFlow
