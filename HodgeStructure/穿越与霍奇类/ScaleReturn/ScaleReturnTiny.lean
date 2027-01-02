import ScaleReturnGrowth

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

theorem round_bound {u : ℝ} (hu : 0 ≤ u) (M : ℕ) :
    ((M + ⌈u⌉₊ : ℕ) : ℝ) + 2 ≤ (M + 3 : ℝ) * (u+2) := by
  have h := Nat.ceil_lt_add_one hu
  rw [Nat.cast_add]
  nlinarith [show 0 ≤ (M:ℝ) * u by positivity]

theorem spare_reach {u C : ℝ} (hc : 0 < C) (hu : 0 ≤ u) (a M : ℕ) :
    reach C a ((M + ⌈u⌉₊ : ℕ) : ℝ) ≤ reach (C * ((M:ℝ)+3) ^ a) a u := by
  unfold reach
  rw [Real.exp_le_exp,Real.exp_le_exp,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (round_bound hu M) a) hc.le

theorem slow_witness {cost : ℝ → ℝ} (hc : ∀ R, 0 ≤ cost R) (hs : Slow cost)
    {C : ℝ} (hp : 0 < C) (a M : ℕ) (r : ℝ) :
    ∃ m : ℕ, M ≤ m ∧ ∃ R ≥ r, reach C a m ≤ R ∧ cost R ≤ m := by
  obtain ⟨R,hR,hr⟩ := hs (C * ((M:ℝ) + 3)^a) (by positivity) a r
  exact ⟨M + ⌈cost R⌉₊, Nat.le_add_right _ _, R,hR,
    (spare_reach hp (hc R) a M).trans hr,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))⟩

end ScaleReturn
