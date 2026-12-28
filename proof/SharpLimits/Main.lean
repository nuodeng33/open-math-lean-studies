module

public import SharpLimits.Obstruction

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

open SecondTerm Filter Topology Asymptotics

theorem not_dense {c : ℝ} (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r → ¬DenseAt m r := by
  filter_upwards [sharp_obstruction hc] with m hm
  exact fun r near dense => hm r near (of_dense dense)

theorem limit {a : ℕ → ℕ} (lo : ∀ m, d m ≤ a m) (hi : ∀ m, a m ≤ D m) :
    Tendsto (measured a) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ hc => measured_upper lo hc⟩
  intro c hc
  filter_upwards [sharp_deficit hc,eventually_gt_atTop 0,T_atTop.eventually_gt_atTop 0]
    with m bound hm hp
  have le : (a m:ℝ) ≤ D m := by exact_mod_cast hi m
  rw [measured,lt_div_iff₀ (by positivity),←div_lt_iff₀ hp]
  exact bound.1.trans_le (sub_le_sub_left le _)

/-- PROB-PACK §6, for the real same-degree model with all
intermediate degrees and cancellation patterns allowed. -/
theorem real_limit :
    Tendsto (fun m : ℕ => deficit m * T m / (m:ℝ)^2) atTop (𝓝 1) :=
  limit (fun _ => le_rfl) d_le_D

theorem algebraic_limit :
    Tendsto (fun m : ℕ => ((m:ℝ)^2-D m)*T m/(m:ℝ)^2) atTop (𝓝 1) :=
  limit d_le_D (fun _ => le_rfl)

theorem gap_limit :
    Tendsto (fun m : ℕ => (gap m:ℝ)*T m/(m:ℝ)^2) atTop (𝓝 0) := by
  have lim := real_limit.sub algebraic_limit
  rw [sub_self] at lim
  apply lim.congr'
  filter_upwards with m
  rw [deficit_decomposition]
  ring

theorem equivalent {a : ℕ → ℕ} (lo : ∀ m, d m ≤ a m) (hi : ∀ m, a m ≤ D m) :
    (fun m : ℕ => (m:ℝ)^2-a m) ~[atTop] (fun m : ℕ => (m:ℝ)^2/T m) := by
  apply isEquivalent_of_tendsto_one
  apply (limit lo hi).congr'
  filter_upwards with m
  rw [measured,Pi.div_apply,div_div_eq_mul_div]

theorem gap_small :
    (fun m : ℕ => (gap m:ℝ)) =o[atTop] (fun m : ℕ => (m:ℝ)^2/T m) := by
  have hr := equivalent (fun _ => le_rfl) d_le_D
  have ha := equivalent d_le_D (fun _ => le_rfl)
  have h₁ : ((fun m : ℕ => (m:ℝ)^2-d m) - (fun m : ℕ => (m:ℝ)^2/T m)) =o[atTop]
      (fun m : ℕ => (m:ℝ)^2/T m) := hr
  have h₂ : ((fun m : ℕ => (m:ℝ)^2-D m) - (fun m : ℕ => (m:ℝ)^2/T m)) =o[atTop]
      (fun m : ℕ => (m:ℝ)^2/T m) := ha
  convert h₁.sub h₂ using 1
  funext m
  simp only [Pi.sub_apply]
  have h := deficit_decomposition m
  unfold deficit at h
  linarith only [h]

end
end MultiplicationBudget.SharpLimits
