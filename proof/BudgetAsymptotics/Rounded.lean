module

public import BudgetAsymptotics.Moments
public import BudgetAsymptotics.Limits

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


/-- Floored row fraction J/S. -/
def fraction (m : ℕ) (i : Fin 8) := rounded (size m) (64 * phase m / (table i).cap)
def H₀ (m : ℕ) (i : Fin 8) := (table i).errorSum (fraction m i)
def H₂ (m : ℕ) (i : Fin 8) := (table i).errorSquare (fraction m i)
def units (m : ℕ) (i : Fin 8) := (depth m : ℝ) + 2 - H₀ m i
def active (m : ℕ) (i : Fin 8) := phase m ∈ Set.Ioc (left i) (right i)

theorem size_pos (m : ℕ) : 0 < size m := by
  unfold size grid
  positivity

theorem active_exists : ∀ᶠ m : ℕ in atTop, ∃ i : Fin 8, active m i ∧
    ∀ j < i, right j < phase m := by
  filter_upwards [base_large] with m hm
  exact profile_exists (phase_range hm)

theorem fraction_bounds {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) :
    0 ≤ fraction m i ∧ fraction m i ≤ 64 * phase m / (table i).cap ∧
    64 * phase m / (table i).cap - fraction m i ≤ 1/size m ∧
    ∀ j, fraction m i * (table i).width j ≤ 1 := by
  have hcap := (profile_bounds i).1
  have hd : 0 < phase m := lt_trans (by norm_num) (phase_range hm).1
  obtain ⟨a, b, c⟩ := rounded_bounds (size_pos m)
    (by positivity : 0 ≤ 64 * phase m / (table i).cap)
  refine ⟨a,b,c,fun j => ?_⟩
  have h₆ := (profile_width i 6).1
  have hw := (profile_width i j).2.1
  have h₁ : 0 < ((table i).cap:ℝ) := by exact_mod_cast hcap
  have h₂ : 0 < ((table i).width 6:ℝ) := by exact_mod_cast h₆
  have hw' : ((table i).width j : ℝ) ≤ (table i).width 6 := by exact_mod_cast hw
  apply le_trans (mul_le_mul b hw' (by positivity) (by positivity))
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 64 * (table i).width 6)).mp hi.2
  rw [div_mul_eq_mul_div, div_le_iff₀ h₁]
  linarith

theorem moments {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) :
    0 ≤ H₂ m i ∧ H₂ m i ≤ H₀ m i ∧ H₀ m i ≤ 7 := by
  have hh := fraction_bounds hm hi
  have hx (j : Fin 7) : 1 - fraction m i * (table i).width j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hh.2.2.2 j),sub_le_self _ (mul_nonneg hh.1 (by positivity))⟩
  unfold H₀ H₂ Profile.errorSum Profile.errorSquare
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, Finset.sum_le_sum fun j _ => ?_, ?_⟩
  · have h := hx j
    exact pow_le_of_le_one h.1 h.2 (by decide)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hx j).2)

theorem phase_rounded {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) :
    613/1000 - 86/size m ≤ 1 - Real.logb 2 (phase m) - H₂ m i := by
  obtain ⟨a,b,c,_⟩ := fraction_bounds hm hi
  have h₁ := phase_rounding (table i) a b c
  have h₂ := table_bound i ⟨hi.1.le,hi.2⟩
  have h₃ := (profile_bounds i).2.2.2.1
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 / size m from
    div_nonneg zero_le_one (size_pos m).le)
  change 613/1000 ≤ 1 - Real.logb 2 (phase m) -
    (table i).errorSquare (64 * phase m / (table i).cap) at h₂
  unfold H₂
  rw [show (86:ℝ)/size m = 86*(1/size m) by ring]
  linarith

end
end MultiplicationBudget.BudgetAsymptotics.Segment
