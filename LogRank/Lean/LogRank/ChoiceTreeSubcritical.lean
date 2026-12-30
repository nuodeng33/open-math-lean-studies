module

public import LogRank.ChoiceTreePolynomial

/-! For every sufficiently large rank cap the same table excludes all subcritical budgets even on every large rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

open ParityGrid (exponent exp_bounds)

theorem ceiling (hl : ℓ ≤ Nat.log 2 r) :
    (height r:ℝ) + high ℓ ≤ 205*(height r:ℝ)^exponent := by
  have hh : (1:ℝ) ≤ height r := by exact_mod_cast height_pos _
  have h₁ : (height r:ℝ) ≤ (height r:ℝ)^exponent := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh exp_bounds.1
  have h₂ : (ℓ:ℝ)/1024 ≤ height r :=
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 1024)).trans
      (by exact_mod_cast hl.trans (Nat.le_succ _))
  unfold high
  linarith only [h₁,Real.rpow_le_rpow (by positivity) h₂ (zero_le_one.trans exp_bounds.1)]

theorem subcritical (hp : 4*p < q) (hr : 1024*q ≤ Nat.log 2 r) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 8*height (commMatrix f).rank ∧
      ((height r:ℝ)/(4096*q))^exponent ≤ detCommComplexity f ∧
      (detCommComplexity f:ℝ) ≤ 205*(height r:ℝ)^exponent ∧
      ProductRate.Each f 1 (detCommComplexity f+1) ∧
      ∀ k : ℕ, k^q ≤ r^p → ∀ b : ℕ, (b:ℝ) ≤ ((height r:ℝ)/(4096*q))^exponent →
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  have hq : 0 < q := by omega
  have hr' : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega,Nat.log_zero_right] at hr
    omega
  obtain ⟨hm,hl⟩ := dyadic hq hr
  have hu := scale_loss hq hl
  obtain ⟨X,Y,_,_,_,_,f,ha,hb,hd,h₁,h₂,h₃⟩ := hardness hm (Nat.div_le_self _ _)
  exact ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,ha,hb,
    hu.trans hd,h₁.trans (ceiling (Nat.div_le_self _ _)),h₂,
    fun k hk b hz => h₃ k (log_slack hp hr' hk) b (hz.trans hu)⟩

end LogRank.ChoiceTree
