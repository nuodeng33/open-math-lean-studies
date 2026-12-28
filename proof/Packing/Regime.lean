module

public import Packing.Clock

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter Topology

namespace Scale

variable {m h r : ℕ} {c : ℝ}

theorem credit (pc : 0 ≤ c) (ph : 0 < h) (hm : 0 < m) (tm : 0 < T m)
    (near : (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r)
    (margin : (c+6*(T m/m))*h*(1+(rate h:ℝ)/T m)+10 ≤ h) :
    ((totalCost m:ℝ)-r+m)*h*steps h (cycles m h) + 10*(m:ℝ)^2 ≤ h*(m:ℝ)^2 := by
  have pm : 0 < (m:ℝ) := by positivity
  have scale : 0 ≤ c*(m:ℝ)^2/T m + 6*m := by positivity
  have le : (totalCost m:ℝ)-r+m ≤ c*(m:ℝ)^2/T m + 6*m := by
    rw [cost_real]
    linarith only [near,show (1:ℝ) ≤ m by exact_mod_cast hm]
  have cmp := mul_le_mul (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) h))
    (time ph tm).2.1.le (by positivity) (by positivity)
  apply (add_le_add_left cmp _).trans
  have eq : (c*(m:ℝ)^2/T m+6*m)*h*(T m+rate h) + 10*(m:ℝ)^2 =
      ((c+6*(T m/m))*h*(1+(rate h:ℝ)/T m)+10)*(m:ℝ)^2 := by
    field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_right margin (by positivity)

lemma choose_h (hc : c < 1) : ∃ h : ℕ, 12 ≤ h ∧ c*h+10 < h := by
  obtain ⟨h,large⟩ := exists_nat_gt (max 12 (10/(1-c)))
  obtain ⟨many,le⟩ := max_lt_iff.mp large
  have : 12 < h := by exact_mod_cast many
  exact ⟨h,this.le,by linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp le]⟩

theorem regime (hc : c < 1) :
    ∃ h : ℕ, 12 ≤ h ∧ ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r →
      Efficient m r h (cycles m h) := by
  let a := max c 0
  have pc : 0 ≤ a := le_max_right _ _
  obtain ⟨h,hu,slack⟩ := choose_h (show a<1 from max_lt hc zero_lt_one)
  have ph : 0 < h := by omega
  have slow : Tendsto (fun m : ℕ => T m/m) atTop (𝓝 0) := by
    simpa only [pow_one] using BudgetAsymptotics.Segment.negligible_power 1
  have inv : Tendsto (fun m : ℕ => (rate h:ℝ)/T m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop T_atTop
  have lim := ((((slow.const_mul 6).const_add a).mul_const (h:ℝ)).mul (inv.const_add 1)).add_const 10
  simp only [mul_zero,add_zero,mul_one] at lim
  refine ⟨h,hu,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds slack),T_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop 0,enough_time ph] with m fit tm hm large
  intro r near
  refine ⟨hu,(time ph tm).2.2,large,(cap ph hm tm).1,credit pc ph hm tm ?_ fit.le⟩
  apply le_trans _ near
  have := mul_le_mul_of_nonneg_right (le_max_left c 0) (sq_nonneg (m:ℝ))
  exact sub_le_sub_left (div_le_div_of_nonneg_right this tm.le) _

end Scale

end
end MultiplicationBudget.Packing
