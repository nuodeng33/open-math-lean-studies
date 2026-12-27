module

public import LogRank.DropProbe

/-! All rows of the selected table can serve as anchors, even
on a small support that could have been completely lost by trimming. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {e : ℝ} {K p : ℕ}

theorem Calibrated.full (h : Calibrated f b K p e) (hk : 0 < K) (hp : 0 < p)
    (x : X) : -1 ≤ gap f b K e univ x := by
  classical
  let U := univ.erase x
  have hx : (∑ i ∈ U, gap f b K e univ i) + gap f b K e univ x = 0 :=
    (sum_erase_add _ _ (mem_univ _)).trans h.zero_sum
  by_cases hu : U.Nonempty
  · have hm : 1 ≤ (U.card:ℝ) := by exact_mod_cast card_pos.mpr hu
    have hy : 0 < (Fintype.card Y:ℝ) := by positivity
    have hc : (U.card:ℝ)+1 = Fintype.card X := by
      exact_mod_cast (card_erase_add_one (mem_univ x)).trans card_univ
    let w := rate f b U univ/e
    have hd : (U.card:ℝ) ≤ (U.card+1:ℝ)*(max (1/2) w)^exponent K p := by
      apply le_of_mul_le_mul_right _ hy
      rw [hc,mul_right_comm (Fintype.card X:ℝ)]
      simpa only [card_univ] using h.control U univ hu univ_nonempty
    have ht := deleted (K := K) hm (by unfold exponent; nlinarith)
      (by unfold exponent; nlinarith) hd
    have he : (∑ i ∈ U, gap f b K e univ i) = U.card*(K*(1-w)) := by
      rw [gap_sum,card_univ]
      unfold w rate
      rw [card_univ]
      have := h.pos
      field_simp
    linarith only [he,hx,ht]
  rw [not_nonempty_iff_eq_empty.mp hu,sum_empty] at hx
  linarith only [hx]

end LogRank.Correlation
