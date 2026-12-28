module

public import LogRank.RealGateGrowth

/-! Every smaller fixed real exponent fails for the communication bound
and for the corresponding sign-grid estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real Filter LogRankConjecture
variable {C c : ℝ}

def target (C c : ℝ) (r : ℕ) := C * (Real.logb 2 r)^c + C

theorem target_bound (hc : 0 < c) (hC : 0 < C) (n : ℕ) :
    target C c (commMatrix (table n)).rank ≤ 2*C*(H (table n):ℝ)^c := by
  let r := (commMatrix (table n)).rank
  have hp : 0 < r := (side_pos n).trans_le (panel_ranks n).1
  have hn : 0 ≤ Real.logb 2 r :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hp)
  have hl : height r ≤ H (table n) := height_mono (le_max_left _ _)
  have hh : 1 ≤ (H (table n):ℝ) := by exact_mod_cast (height_pos r).trans_le hl
  have h₁ := Real.rpow_le_rpow hn ((log_height r).1.le.trans
    (by exact_mod_cast hl : (height r:ℝ) ≤ H (table n))) hc.le
  have h₂ := Real.one_le_rpow hh hc.le
  change C*(Real.logb 2 r)^c+C ≤ _
  rw [two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hC.le) (le_mul_of_one_le_right hC.le h₂)

theorem beyond (hc : 0 < c) (h : c < exponent) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, target C c (commMatrix (table n)).rank < (side n:ℝ)-2 := by
  filter_upwards [eventually_ge_atTop 1,height_growth hc h (show 0 < 2*C by positivity)]
    with n hn hs
  have h₁ : (3:ℝ)^n+2 ≤ (side n:ℝ) := by
    have hd : 3^n ≤ 2*n*3^n := Nat.le_mul_of_pos_left _ (by omega)
    have := raw_price n
    have hm : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show 3^n+2 ≤ side n by omega)
  exact lt_of_le_of_lt (target_bound hc hC n)
    (hs.trans_le (le_sub_iff_add_le.mpr h₁))

end LogRank.ParityGrid
