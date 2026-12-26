module

public import Variations.RobustGrowth

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open AlgebraicBoundary SecondTerm Filter Asymptotics

def measured (a : ℕ → ℕ) (m : ℕ) := ((m:ℝ)^2-a m)*T m/(m:ℝ)^2

variable {a : ℕ → ℕ}

lemma measured_lower (ha : ∀ m, a m ≤ D m) {c : ℝ} (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, c < measured a m := by
  filter_upwards [deficit_lower hc,eventually_gt_atTop 0,
    T_atTop.eventually (eventually_gt_atTop 0)] with m h hm hp
  have le : (a m:ℝ) ≤ D m := by exact_mod_cast ha m
  rw [measured,lt_div_iff₀ (by positivity),←div_lt_iff₀ hp]
  exact h.1.trans_le (sub_le_sub_left le _)

lemma measured_upper (ha : ∀ m, d m ≤ a m) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ m : ℕ in atTop, measured a m < c := by
  filter_upwards [TaperedConstruction.relative_leading _ (sub_pos.mpr hc),
    T_atTop.eventually (eventually_gt_atTop 0)] with m h hp
  rw [add_sub_cancel] at h
  have le : (d m:ℝ) ≤ a m := by exact_mod_cast ha m
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left le _) hp.le) (sq_nonneg _)) h

theorem bounds (lo : ∀ m, d m ≤ a m) (hi : ∀ m, a m ≤ D m) :
    constant ≤ liminf (measured a) atTop ∧
    liminf (measured a) atTop ≤ limsup (measured a) atTop ∧
    limsup (measured a) atTop ≤ 1 := by
  have ub := isBoundedUnder_of_eventually_le
    ((measured_upper lo (show (1:ℝ)<2 by norm_num)).mono fun _ h => h.le)
  have lb := isBoundedUnder_of_eventually_ge ((measured_lower hi positive).mono fun _ h => h.le)
  exact ⟨(le_liminf_iff ub.isCoboundedUnder_flip lb).mpr (fun _ h => measured_lower hi h),
    liminf_le_limsup ub lb,
    (limsup_le_iff lb.isCoboundedUnder_le ub).mpr (fun _ h => measured_upper lo h)⟩

theorem robust_growth :
    constant ≤ liminf (fun m => deficit m * T m / (m:ℝ)^2) atTop ∧
    liminf (fun m => deficit m * T m / (m:ℝ)^2) atTop ≤
      limsup (fun m => deficit m * T m / (m:ℝ)^2) atTop ∧
    limsup (fun m => deficit m * T m / (m:ℝ)^2) atTop ≤ 1 :=
  bounds (fun _ => le_rfl) d_le_D

theorem algebraic_growth :
    constant ≤ liminf (measured D) atTop ∧
    liminf (measured D) atTop ≤ limsup (measured D) atTop ∧
    limsup (measured D) atTop ≤ 1 :=
  bounds d_le_D (fun _ => le_rfl)

theorem order (lo : ∀ m, d m ≤ a m) (hi : ∀ m, a m ≤ D m) :
    (fun m : ℕ => (m:ℝ)^2-a m) =Θ[atTop] (fun m : ℕ => (m:ℝ)^2/T m) := by
  have h₀ : 0 < constant/2 := half_pos positive
  have h₁ := measured_lower hi (half_lt_self positive)
  have h₂ := measured_upper lo (show (1:ℝ)<2 by norm_num)
  have both : ∀ᶠ m : ℕ in atTop, 0 < T m ∧ 0 ≤ (m:ℝ)^2-a m ∧
      constant/2*((m:ℝ)^2/T m) ≤ (m:ℝ)^2-a m ∧
      (m:ℝ)^2-a m ≤ 2*((m:ℝ)^2/T m) := by
    filter_upwards [eventually_gt_atTop 0,T_atTop.eventually (eventually_gt_atTop 0),h₁,h₂]
      with m hm hp lower upper
    rw [measured,lt_div_iff₀ (by positivity),←div_lt_iff₀ hp,mul_div_assoc] at lower
    rw [measured,div_lt_iff₀ (by positivity),←lt_div_iff₀ hp,mul_div_assoc] at upper
    exact ⟨hp,le_trans (by positivity) lower.le,lower.le,upper.le⟩
  constructor
  · apply isBigO_iff.mpr
    refine ⟨2,?_⟩
    filter_upwards [both] with m h
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.2.1,abs_of_nonneg
      (div_nonneg (sq_nonneg _) h.1.le)]
    exact h.2.2.2
  apply isBigO_iff.mpr
  refine ⟨(constant/2)⁻¹,?_⟩
  filter_upwards [both] with m h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.2.1,
    abs_of_nonneg (div_nonneg (sq_nonneg _) h.1.le),le_inv_mul_iff₀ h₀]
  exact h.2.2.1

theorem deficit_theta : deficit =Θ[atTop] (fun m : ℕ => (m:ℝ)^2/T m) :=
  order (fun _ => le_rfl) d_le_D

end
end MultiplicationBudget.Variations
