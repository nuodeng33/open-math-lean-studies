module

public import LogRank.PaneFlowValue

/-! The dyadic expansion retains a fixed pair with positive signed mean. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


namespace Band
variable [DecidableEq H] [DecidableEq L] {K n : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
   {U : Finset Y} (A : Spectrum x U) (B : Spectrum y U)
   {z : Y → Z → ℝ} {Q : Matrix Z (H × L) ℝ}

def score (z : Y → Z → ℝ) (Q : Matrix Z (H × L) ℝ)
    (j r : ℕ) (i : Y) :=
  value Q (z i) (part A (slice A j) (x i)) (part B (slice B r) (y i))

variable (h : Selected K U x y z Q)

theorem remainder_bound (A : Spectrum x U) (n : ℕ)
    (ha : (Fintype.card H:ℝ) * (1/(2:ℝ)^n) ≤ 1/(K:ℝ)^10000) :
    avg U (fun i => part A (below A n) (x i) ⬝ᵥ part A (below A n) (x i))
      ≤ 1/(K:ℝ)^10000 := by
  simp only [part_norm]
  exact (below_avg A n).trans ha

include h in
theorem expand (n : ℕ) (i : Y) :
    value Q (z i) (x i) (y i) =
      (∑ j ∈ range n, ∑ r ∈ range n, score A B z Q j r i) +
      value Q (z i) (part A (below A n) (x i)) (y i) +
      value Q (z i) (x i) (part B (below B n) (y i)) +
      -value Q (z i) (part A (below A n) (x i)) (part B (below B n) (y i)) := by
  rw [value_sub Q (z i) (x i) (part A (below A n) (x i)) (y i) (part B (below B n) (y i)),
    ← parts A h.nonempty h.xunit,← parts B h.nonempty h.yunit,value_sum]
  rfl

include h in
theorem mean_lower (hK : 2^256 ≤ K)
    (ha : (Fintype.card H:ℝ) * (1/(2:ℝ)^n) ≤ 1/(K:ℝ)^10000)
    (hb : (Fintype.card L:ℝ) * (1/(2:ℝ)^n) ≤ 1/(K:ℝ)^10000) :
    1/(K:ℝ)^1200 ≤
    (∑ j ∈ range n, ∑ r ∈ range n, avg U (score A B z Q j r)) + 3 * (1/(K:ℝ)^3000) := by
  let u i := part A (below A n) (x i)
  let w i := part B (below B n) (y i)
  have hu := remainder_bound A n ha
  have hw := remainder_bound B n hb
  have hx := mean_small (big hK) h.nonempty (fun i => value Q (z i) (u i) (y i))
    ((avg_mono (fun i hi => value_left h.short (h.zunit i hi) (u i) (h.yunit i hi))).trans hu)
  have hy := mean_small (big hK) h.nonempty (fun i => value Q (z i) (x i) (w i))
    ((avg_mono (fun i hi => value_right h.short (h.zunit i hi) (h.xunit i hi) (w i))).trans hw)
  have hz := mean_small (big hK) h.nonempty (fun i => -value Q (z i) (u i) (w i))
    ((avg_mono (fun i hi => by
      rw [neg_sq]
      exact value_left h.short (h.zunit i hi) (u i)
        ((part_short B (below B n) (y i)).trans (h.yunit i hi)))).trans hu)
  have hs := avg_mono h.signal
  rw [avg_const h.nonempty] at hs
  simp_rw [expand A B h n,avg_add,avg_sum] at hs
  change _ ≤ _ + avg U (fun i => value Q (z i) (u i) (y i)) +
    avg U (fun i => value Q (z i) (x i) (w i)) +
    avg U (fun i => -value Q (z i) (u i) (w i)) at hs
  linarith only [hs,hx,hy,hz]

include h in
theorem mean_pair (hK : 2^256 ≤ K) (hn : n^2 ≤ K)
    (ha : (Fintype.card H:ℝ) * (1/(2:ℝ)^n) ≤ 1/(K:ℝ)^10000)
    (hb : (Fintype.card L:ℝ) * (1/(2:ℝ)^n) ≤ 1/(K:ℝ)^10000) :
    ∃ j r : ℕ, 128 / (K:ℝ)^1202 ≤ avg U (score A B z Q j r) := by
  by_contra! hm
  have hu := mean_lower A B h hK ha hb
  have ht := sum_le_sum (s := range n) fun j _ =>
    sum_le_sum (s := range n) fun r _ => (hm j r).le
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  rw [← mul_assoc,← sq] at ht
  have hk := big hK
  have hp := pos hk
  have hn' : (n:ℝ)^2 ≤ K := by exact_mod_cast hn
  replace ht := ht.trans (mul_le_mul_of_nonneg_right hn' (by positivity))
  rw [show (K:ℝ) * (128/(K:ℝ)^1202) = 128/(K:ℝ)^1201 by
    rw [show 1202 = 1201+1 by decide,pow_succ]; field_simp] at ht
  rw [div_eq_mul_one_div (128:ℝ)] at ht
  linarith only [hu,ht,inv_gap hk (by decide : 1200 < 1201),
    inv_gap hk (by decide : 1200 < 3000),show 0 < 1/(K:ℝ)^1200 by positivity]

end Band

end LogRank.PaneFlow
