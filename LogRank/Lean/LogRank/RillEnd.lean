module

public import LogRank.RillEndDiscrete
public import LogRank.RillEndCoefficient
public import LogRank.RolloverLeading

/-! Convert the family of integer estimates to a uniform asymptotic statement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Real Matrix LogRankConjecture Filter
variable {n : ℕ} {c : ℝ}

theorem Before.leading (h : Before n) (hn : 8 ≤ n) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp ((output n:ℝ) / √(2*(input n:ℝ)) * √(J * log J)) := by
  obtain ⟨m,hm⟩ := h.discrete
  have ha : 4 ≤ input n := by
    unfold input
    have hh : 1 ≤ (n-1)^4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hb : 1 ≤ output n := by
    change 0 < 64*(n+4)^2
    positivity
  exact Rollover.convert ha hb m hm

theorem leading (h : ∀ n : ℕ, 8 ≤ n → Before n) (hc : √8 < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (c * √(J * log J)) := by
  obtain ⟨n,hn,hlt⟩ := coefficient_lt hc
  filter_upwards [(h n hn).leading hn] with r hr X Y _ _ f hf
  exact (hr X Y f hf).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le (sqrt_nonneg _)))

end LogRank.RillRun
