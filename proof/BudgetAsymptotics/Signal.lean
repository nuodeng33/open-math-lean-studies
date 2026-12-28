module

public import BudgetAsymptotics.Reciprocal

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


theorem reciprocal_upper {a m L v : ℝ} (ha : 0 < a)
    (hL : 7 < L) (hv : v ≤ 7) (hv' : 0 ≤ v) (hc : a*L ≤ m)
    (hs : a^2 * (L^2-L+v) < m^2) :
    m^2 / (m^2-a^2*(L^2-L+v)) ≤ L+v+49/(L-7) := by
  have hp := sub_pos.mpr hs
  have hq := sub_pos.mpr (show v < L from hv.trans_lt hL)
  have h₀ : 0 < L := by linarith
  have hp' : 0 ≤ L^2 - L + v := by nlinarith
  calc
    _ ≤ L^2/(L-v) := by
      rw [div_le_div_iff₀ hp hq]
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) hp'
      linarith
    _ = L+v+v^2/(L-v) := by field_simp; ring
    _ ≤ L+v+49/(L-7) := add_le_add_right
      (div_le_div₀ (by norm_num) (by nlinarith [pow_le_pow_left₀ hv' hv 2]) (sub_pos.mpr hL) (by linarith)) _

theorem phase_rounded_le {m : ℕ} {i : Fin 8} (hm : 1 ≤ base m) (hi : active m i) :
    (table i).shortfall (phase m) ≤ H₂ m i := by
  obtain ⟨_,h,_,_⟩ := fraction_bounds hm hi
  have hd : 0 < phase m := lt_trans (by norm_num) (phase_range hm).1
  have hw := (profile_width i 6).1
  have hc := (profile_bounds i).1
  unfold Profile.shortfall H₂ Profile.errorSquare
  apply Finset.sum_le_sum
  intro j _
  have hw' := (profile_width i j).2.1
  have hh : 64 * phase m / (table i).cap * (table i).width j ≤ 1 := by
    have hh' := (le_div_iff₀ (by positivity : (0:ℝ) < 64*(table i).width 6)).mp hi.2
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have aux : ((table i).width j : ℝ) ≤ (table i).width 6 := by exact_mod_cast hw'
    linarith [mul_le_mul_of_nonneg_left aux hd.le]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hh)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h (by positivity)) _) 2

open Classical in
def choice (m : ℕ) : Fin 8 := if h : 1 ≤ base m then (profile_exists (phase_range h)).choose else 0

theorem chosen {m : ℕ} (hm : 1 ≤ base m) :
    active m (choice m) ∧ ∀ j < choice m, right j < phase m := by
  rw [choice,dite_eq_left hm]
  exact (profile_exists (phase_range hm)).choose_spec

def signal (m : ℕ) := (table (choice m)).value (phase m)
def length (m : ℕ) := covered m (choice m)
def remainder (m : ℕ) := (m:ℝ)^2 / ((m:ℝ)^2 - length m) - (T m + V m)
def error (m : ℕ) := 86 / size m + 32 * roundingCost m +
  (V m - Real.logb 2 (level m)) + Real.logb 2 (inflation m)

theorem signal_bounds : ∀ᶠ m : ℕ in atTop, signal m ∈ Set.Icc (613/1000 : ℝ) 4 := by
  filter_upwards [base_large] with m hm
  have hi := (chosen hm).1
  have hp := (phase_log_bounds hm).1
  refine ⟨table_bound _ ⟨hi.1.le, hi.2⟩,?_⟩
  have hs : 0 ≤ (table (choice m)).shortfall (phase m) := by
    unfold Profile.shortfall
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold signal Profile.value
  linarith

theorem error_zero : Tendsto error atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := (86:ℝ))).div_atTop size_atTop
  unfold error
  simpa only [mul_zero,add_zero] using
    ((h₁.add (roundingCost_zero.const_mul 32)).add log_level_error).add log_inflation_zero

end
end MultiplicationBudget.BudgetAsymptotics.Segment
