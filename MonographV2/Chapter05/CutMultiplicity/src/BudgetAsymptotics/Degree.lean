module

public import BudgetAsymptotics.Loss

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


theorem displacement {p x h t : ℝ} (hp : 0 < p) (ht : 256 ≤ t)
    (hx : 0 < x) (h₁ : p ≤ 2*t*x) (hh : 0 ≤ h) (h₂ : h*t^4 ≤ 144*p) :
    0 < x-h ∧ 0 ≤ p/(x-h) - p/x ∧ p/(x-h) - p/x ≤ 1152/t^2 := by
  have ht' : 0 < t := by linarith
  have ht₃ : 576 ≤ t^3 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 256) ht 3
    linarith
  have h₃ : 2*h ≤ x := by
    apply (mul_le_mul_iff_left₀ (show 0 < t^4 by positivity)).mp
    linarith only [h₂,h₁,mul_le_mul_of_nonneg_right ht₃ (mul_pos ht' hx).le]
  have hy : 0 < x-h := by linarith
  have h₄ : p ≤ 4*t*(x-h) := by linarith [mul_le_mul_of_nonneg_left h₃ ht'.le]
  have h₅ := mul_le_mul h₁ h₄ hp.le (by positivity)
  refine ⟨hy,sub_nonneg.mpr (div_le_div_of_nonneg_left hp.le hy (by linarith)),?_⟩
  rw [show p/(x-h)-p/x = p*h/(x*(x-h)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < t^2 by positivity)).mp
  linarith only [h₅,mul_le_mul_of_nonneg_left h₂ hp.le]

def degree (m : ℕ) : ℕ := R m (choice m)
def raw (m : ℕ) : ℕ := B m (choice m)
def term (m : ℕ) := (m:ℝ)^2/((m:ℝ)^2 - degree m) - (T m + V m)

theorem gap_estimate : ∀ᶠ m : ℕ in atTop,
    raw m ≤ degree m ∧ ((degree m:ℝ) - raw m) * T m^4 ≤ 144*(m:ℝ)^2 := by
  filter_upwards [room_eventually,base_large] with m hr hm
  have h := hr _ (chosen hm).1
  obtain ⟨h₁,h₂⟩ := h.placement_loss
  change raw m ≤ degree m at h₁
  have he : (((degree m - raw m : ℕ):ℝ)) * q m ≤ 9*(m:ℝ)^2 := by exact_mod_cast h₂
  rw [Nat.cast_sub h₁,q_cast] at he
  refine ⟨h₁,?_⟩
  have hl : (raw m:ℝ) ≤ degree m := by exact_mod_cast h₁
  linarith only [he,mul_le_mul_of_nonneg_left h.grid_fourth (sub_nonneg.mpr hl)]

theorem term_estimate : ∀ᶠ m : ℕ in atTop,
    degree m < m^2 ∧ 0 ≤ term m - remainder m ∧ term m - remainder m ≤ 1152 / T m ^ 2 := by
  filter_upwards [room_eventually,base_large,gap_estimate,remainder_window,B_eq,budget_window]
      with m hr hm hg hw he hb
  have h := hr _ (chosen hm).1
  have ht := h.big
  have hp : 0 < (m:ℝ) := by exact_mod_cast h.positive
  have hx : (raw m:ℝ) < (m:ℝ)^2 := by exact_mod_cast h.degree_bound
  have hl : (raw m:ℝ) ≤ degree m := by exact_mod_cast hg.1
  change (raw m:ℝ) = length m at he
  rw [remainder,← he] at hw
  have h₁ := (div_le_iff₀ (sub_pos.mpr hx)).mp
    (show (m:ℝ)^2 / ((m:ℝ)^2-raw m) ≤ 2*T m by linarith [hb.2.2.2.2.1,hw.2])
  have h₂ := displacement (by positivity) ht (sub_pos.mpr hx) h₁ (sub_nonneg.mpr hl) hg.2
  rw [sub_sub_sub_cancel_right] at h₂
  rw [term,remainder,← he,sub_sub_sub_cancel_right]
  exact ⟨by exact_mod_cast sub_pos.mp h₂.1,h₂.2⟩

theorem term_sub_remainder_zero : Tendsto (fun m => term m - remainder m) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1152:ℝ))).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp T_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (term_estimate.mono fun _ he => he.2.1) (term_estimate.mono fun _ he => he.2.2)

theorem term_sub_signal_zero : Tendsto (fun m => term m - signal m) atTop (𝓝 0) := by
  simpa only [sub_add_sub_cancel,add_zero] using
    term_sub_remainder_zero.add remainder_sub_signal_zero

end
end MultiplicationBudget.BudgetAsymptotics.Segment
