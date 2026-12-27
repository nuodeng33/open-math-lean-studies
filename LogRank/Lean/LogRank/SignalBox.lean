module

public import LogRank.SignalLaw

/-! The error-conditioned law on the entire calibrated table
controls every rectangular test with a common additive loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset SparsePhase LogRank.Positive Correlation

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {b : Bool}
    {e : ℝ} {K p t : ℕ}

def reward (f : X → Y → Bool) (b : Bool) (e : ℝ) (x : X) (y : Y) :=
  3*e - 4*error f b x y

omit [Fintype X] [Fintype Y] in
theorem box_reward (S : Finset X) (T : Finset Y) :
    box (reward f b e) S T = 3*e*vol S T - 4*misses f S T b := by
  rw [← count]
  simp only [reward,box,vol,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

def threshold (t : ℕ) := 3*(3*t+6)

theorem power_price {w : ℝ} (hw : 0 ≤ w) (hh : w ≤ 3/4)
    (ha : threshold t ≤ Correlation.exponent K p) :
    w^Correlation.exponent K p ≤ (2^(3*t+6):ℝ)⁻¹ := by
  apply (pow_le_pow_of_le_one hw (by linarith) ha).trans
  rw [threshold,pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ hw hh 3).trans (by norm_num)) _

theorem rectangle (h : Correlation.Calibrated f b K p e) (ha : threshold t ≤ Correlation.exponent K p)
    (S : Finset X) (T : Finset Y) :
    box (reward f b e) S T ≤ 3*e*area X Y*(2^(3*t+6):ℝ)⁻¹ := by
  have he := h.pos
  by_cases hs : 0 < box (reward f b e) S T
  case neg => exact (le_of_not_gt hs).trans (by unfold area; positivity)
  have hu : S.Nonempty := by
    by_contra hz
    simp [box,not_nonempty_iff_eq_empty.mp hz] at hs
  have hv : T.Nonempty := by
    by_contra hz
    simp [box,not_nonempty_iff_eq_empty.mp hz] at hs
  rw [box_reward] at hs ⊢
  have hp := vol_pos hu hv
  unfold vol at hp hs
  have ht : max (1/2) (rate f b S T/e) ≤ 3/4 := by
    apply max_le (by norm_num)
    rw [div_le_iff₀ he,rate,div_le_iff₀ hp]
    linarith only [hs]
  have hh : vol S T ≤ area X Y * (2^(3*t+6):ℝ)⁻¹ := by
    apply (h.control S T hu hv).trans
    exact mul_le_mul_of_nonneg_left (power_price (le_max_of_le_left (by norm_num)) ht ha)
      (by positivity)
  rw [mul_assoc (3*e) (area X Y)]
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hh (by positivity))

end LogRank.Signal
