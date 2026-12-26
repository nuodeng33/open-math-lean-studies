module

public import Variations.Integer

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open SecondTerm

def growthLog := Real.logb 2 (3/2 : ℝ)
def slope := 2+18/growthLog
def startCount (m : ℕ) := ⌈2*T m⌉₊+4
def pairCount (m : ℕ) := ⌈T m/growthLog⌉₊+2

lemma growth_pos : 0 < growthLog :=
  Real.logb_pos (by norm_num) (by norm_num)

lemma slope_pos : 0 < slope := by
  have := growth_pos
  unfold slope
  positivity

lemma rise_power (j : ℕ) : (3/2:ℝ)^j + 1 ≤ rise (j+2) := by
  induction j with
  | zero => norm_num [rise,grow]
  | succ j ih =>
    have part : rise (j+2) + 1 ≤ 2 * max 1 (rise (j+2)/2) + 2 := by omega
    have wid : (rise (j+2):ℝ) + 1 ≤ 2 * (max 1 (rise (j+2)/2) : ℕ) + 2 := by
      exact_mod_cast part
    rw [pow_succ,show j+1+2=j+2+1 by omega,rise,grow,Nat.cast_add]
    linarith only [ih,wid]

variable {m r : ℕ}

lemma start_large (hm : 0 < m) (hr : r ≤ totalCost m) : 2*r < 2^startCount m := by
  have pos : 0 < (m:ℝ) := by positivity
  have he : (m:ℝ)^2 ≤ 2^⌈2*T m⌉₊ := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    norm_num
    exact Nat.le_ceil _
  have small : m^2 ≤ 2^⌈2*T m⌉₊ := by exact_mod_cast he
  have bound : r ≤ 6*m^2 := by unfold totalCost at hr;nlinarith
  rw [startCount,pow_add]
  nlinarith

lemma enough_pairs (hm : 0 < m) : m < rise (pairCount m) := by
  let j := ⌈T m/growthLog⌉₊
  have le : (m:ℝ) ≤ (3/2:ℝ)^j := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [Real.logb_pow]
    exact (div_le_iff₀ growth_pos).mp (Nat.le_ceil _)
  have h : (m:ℝ)+1 ≤ rise (j+2) := (add_le_add_left le _).trans (rise_power j)
  exact_mod_cast h

lemma factor_bound (hp : 0 < T m) :
    (factor (startCount m) (pairCount m):ℝ) ≤ slope*T m+60 := by
  have log := growth_pos
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ 2*T m by positivity)
  have h₂ := Nat.ceil_lt_add_one (div_nonneg hp.le log.le)
  unfold factor pairCount startCount slope
  push_cast
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [h₁,h₂]

end
end MultiplicationBudget.Variations
