module

public import LogRank.CriticalGate
public import LogRank.ParityScale

/-! At the critical exponent the denominator only involves a second integer logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real LogRankConjecture

theorem critical_budget (hn : 0 < n) {b : ℝ} (hb : (side n:ℝ)-2 ≤ b) :
    (H (table n):ℝ)^exponent ≤ 800 * (height (H (table n)):ℝ)^(exponent-1) * b := by
  have hs : 2 ≤ side n := by rw [side_eq]; have hh := (width_bounds hn).1; omega
  have ht : 2*(n:ℝ)*3^n + 2 ≤ side n := by
    exact_mod_cast (show 2*n*3^n+2 ≤ side n by have := raw_price n; omega)
  apply (critical_size hn (actual_upper hn) (second_height n)).trans
  have h₁ : 2*((n:ℝ)*3^n) ≤ b := by linarith only [ht,hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 800*(height (H (table n)):ℝ)^(exponent-1)))
  exact le_of_eq (by ring)

theorem critical_debit (hn : 0 < n) :
    (H (table n):ℝ)^exponent ≤ 800 * (height (H (table n)):ℝ)^(exponent-1) *
      debit (table n) (side n) := by
  apply critical_budget hn
  linarith only [debit_ge n]

theorem critical_depth (hn : 0 < n) :
    (H (table n):ℝ)^exponent ≤ 800 * (height (H (table n)):ℝ)^(exponent-1) *
      (detCommComplexity (table n):ℝ) := by
  apply critical_budget hn
  have hs : (side n:ℝ) ≤ (detCommComplexity (table n):ℝ)+2 := by exact_mod_cast cost_lower n
  linarith only [hs]

end LogRank.ParityGrid
