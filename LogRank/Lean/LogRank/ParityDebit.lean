module

public import LogRank.ParityMeter

/-! Measure the decay of an even-grid moment in bits per row of the grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real LogRankConjecture
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def debit (f : X → Y → Bool) (t : ℕ) := -logb 2 (moment f t) / t

theorem moment_pos (f : X → Y → Bool) (ht : Even t) : 0 < moment f t := by
  have hp := protocol_price f ht
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hp) (by positivity)

theorem debit_le (f : X → Y → Bool) (ht : Even t) (hp : 0 < t) :
    debit f t ≤ detCommComplexity f + (1:ℝ) := by
  have hf := moment_pos f ht
  have hh := (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1) (protocol_price f ht))
  rw [logb_one,logb_mul (by positivity) hf.ne',logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hh
  push_cast at hh
  rw [debit,div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem debit_ge (n : ℕ) : (side n : ℝ) - 1 ≤ debit (table n) (side n) := by
  let _ : Nonempty (Fin (letters n)) := ⟨⟨0,letters_pos n⟩⟩
  have hp := side_pos n
  have hf := moment_pos (table n) (side_even n)
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 2^(side n * side n) * moment (table n) (side n)) (price_upper n)
  rw [logb_mul (by positivity) hf.ne',logb_pow,logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hh
  rw [debit,le_div_iff₀ (by positivity)]
  push_cast at hh
  linarith only [hh]

end LogRank.ParityGrid
