module

public import ShiftProfiles.Obstruction

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter AlgebraicBoundary

variable {a : ℕ → ℕ}

lemma measured_below (ha : ∀ m, a m ≤ D m) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ m : ℕ in atTop, c < measured a m := by
  filter_upwards [ShiftProfiles.deficit_lower hc,eventually_gt_atTop 0,
    T_atTop.eventually (eventually_gt_atTop 0)] with m h hm hp
  have le : (a m:ℝ) ≤ D m := by exact_mod_cast ha m
  rw [measured,lt_div_iff₀ (by positivity),←div_lt_iff₀ hp]
  exact h.1.trans_le (sub_le_sub_left le _)

theorem bounds (lo : ∀ m, d m ≤ a m) (hi : ∀ m, a m ≤ D m) :
    1/2 ≤ liminf (measured a) atTop ∧
    liminf (measured a) atTop ≤ limsup (measured a) atTop ∧
    limsup (measured a) atTop ≤ 1 := by
  have ub := isBoundedUnder_of_eventually_le
    ((measured_upper lo (show (1:ℝ)<2 by norm_num)).mono fun _ h => h.le)
  have lb := isBoundedUnder_of_eventually_ge
    ((measured_below hi (show (0:ℝ)<1/2 by norm_num)).mono fun _ h => h.le)
  exact ⟨(le_liminf_iff ub.isCoboundedUnder_flip lb).mpr (fun _ h => measured_below hi h),
    (Variations.bounds lo hi).2⟩

/-- The original model, with unrestricted intermediate polynomial degrees. -/
theorem adaptive_half :
    1/2 ≤ liminf (fun m => SecondTerm.deficit m * T m / (m:ℝ)^2) atTop ∧
    liminf (fun m => SecondTerm.deficit m * T m / (m:ℝ)^2) atTop ≤
      limsup (fun m => SecondTerm.deficit m * T m / (m:ℝ)^2) atTop ∧
    limsup (fun m => SecondTerm.deficit m * T m / (m:ℝ)^2) atTop ≤ 1 :=
  ShiftProfiles.bounds (fun _ => le_rfl) d_le_D

theorem algebraic_half :
    1/2 ≤ liminf (measured D) atTop ∧
    liminf (measured D) atTop ≤ limsup (measured D) atTop ∧
    limsup (measured D) atTop ≤ 1 :=
  ShiftProfiles.bounds d_le_D (fun _ => le_rfl)

end
end MultiplicationBudget.ShiftProfiles
