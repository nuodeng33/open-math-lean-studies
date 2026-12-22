module

public import ReverseBounds.Main

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm AlgebraicBoundary

lemma signal_mono {m : ℕ} {r s : ℝ} (hr : r ≤ s) (hs : s < (m:ℝ)^2) :
    signal m r ≤ signal m s := by
  apply sub_le_sub_right
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hs) (sub_le_sub_left hr _)

theorem all_capped_signals {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      signal m (cappedAll m) ≤ signal m (cappedReal m) ∧
      signal m (cappedReal m) ≤ signal m (cappedD m) ∧
      signal m (cappedD m) ≤ 7/2+δ := by
  filter_upwards [eventually_ge_atTop 3,capped_signal hd] with m hm high
  have h := capped_order m
  have hu : (cappedD m:ℝ) < (m:ℝ)^2 := by
    exact_mod_cast h.2.2.2.trans_lt (FiveUpper.D_lt_square hm)
  have hr : (cappedReal m:ℝ) ≤ cappedD m := by exact_mod_cast h.2.1
  exact ⟨signal_mono (by exact_mod_cast h.1) (hr.trans_lt hu),signal_mono hr hu,high⟩

theorem seven_halves :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, signal m (cappedReal m) ≤ 7/2+δ := by
  intro δ hd
  filter_upwards [all_capped_signals hd] with _ h
  exact h.2.1.trans h.2.2

end
end MultiplicationBudget.ReverseBounds
