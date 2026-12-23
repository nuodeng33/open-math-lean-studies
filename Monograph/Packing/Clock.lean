module

public import Packing.Room

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter Topology

namespace Scale

def cycles (m h : ℕ) := ⌈T m / rate h⌉₊

variable {m h : ℕ}

theorem time (ph : 0 < h) (tm : 0 < T m) :
    T m ≤ steps h (cycles m h) ∧
      (steps h (cycles m h):ℝ) < T m+rate h ∧ 0 < cycles m h := by
  have p : 0 < (rate h:ℝ) := by exact_mod_cast rate_pos ph
  have one : T m ≤ (cycles m h:ℝ)*rate h := (div_le_iff₀ p).mp (Nat.le_ceil _)
  have two : (cycles m h:ℝ) < T m/rate h+1 := Nat.ceil_lt_add_one (by positivity)
  have pos : 0 < (cycles m h:ℝ) := lt_of_lt_of_le (div_pos tm p) (Nat.le_ceil _)
  rw [steps,Nat.cast_mul]
  field_simp at two
  exact ⟨by linarith only [one],by linarith only [two],by exact_mod_cast pos⟩

lemma cap (ph : 0 < h) (hm : 0 < m) (tm : 0 < T m) :
    m ≤ 2^steps h (cycles m h) ∧ 2^steps h (cycles m h) ≤ 2^rate h*m := by
  obtain ⟨lo,hi,_⟩ := time ph tm
  have pm : 0 < (m:ℝ) := by positivity
  have upper : (m:ℝ) ≤ 2^steps h (cycles m h) := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) pm (by positivity)).mp
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    exact lo
  have lower : (2:ℝ)^steps h (cycles m h) ≤ 2^rate h*m := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [Real.logb_pow,Real.logb_mul (by positivity) pm.ne',Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one,mul_one,add_comm]
    exact hi.le
  exact ⟨by exact_mod_cast upper,by exact_mod_cast lower⟩

theorem cycles_grow (ph : 0 < h) : Tendsto (fun m => cycles m h) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have pos : 0 < (rate h:ℝ) := by exact_mod_cast rate_pos ph
  filter_upwards [T_atTop.eventually_ge_atTop (k*(rate h:ℝ))] with m le
  have bound : (k:ℝ) ≤ cycles m h := ((le_div_iff₀ pos).mpr le).trans (Nat.le_ceil _)
  exact_mod_cast bound

theorem enough_time (ph : 0 < h) :
    ∀ᶠ m : ℕ in atTop, 2*steps h (cycles m h) ≤ m := by
  have slow : Tendsto (fun m : ℕ => T m/m) atTop (𝓝 0) := by
    simpa only [pow_one] using BudgetAsymptotics.Segment.negligible_power 1
  filter_upwards [T_atTop.eventually_ge_atTop (rate h:ℝ),eventually_gt_atTop 0,
    slow.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with m late hm le
  have tm : 0 < T m := lt_of_lt_of_le (by exact_mod_cast rate_pos ph) late
  have bound := (time ph tm).2.1
  have fit : 2*(steps h (cycles m h):ℝ) ≤ m := by
    linarith only [bound,late,(div_lt_iff₀ (show (0:ℝ)<m by positivity)).mp le]
  exact_mod_cast fit

end Scale

end
end MultiplicationBudget.Packing
