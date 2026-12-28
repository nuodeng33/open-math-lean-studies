module

public import TaperedConstruction.Forward

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open Filter SecondTerm AlgebraicBoundary
open scoped Topology

lemma normalized_deficit :
    ∀ᶠ m : ℕ in atTop,
      0 ≤ deficit m / (m:ℝ)^2 ∧ deficit m / (m:ℝ)^2 ≤ 1/T m + 48/T m^2 := by
  filter_upwards [Geometric.window_eventually,real_deficit] with m w h
  have hp := w.positive
  have ht := w.t_pos
  have h₁ : leading m ≤ (m:ℝ)^2/T m :=
    div_le_div_of_nonneg_left (by positivity) ht (by linarith [w.log_nonneg])
  refine ⟨div_nonneg h.1.le (sq_nonneg _),?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (m:ℝ)^2/T m + 48*scale m := h.2.trans (add_le_add_left h₁ _)
    _ = _ := by rw [scale];ring

theorem relative_deficit_zero :
    Tendsto (fun m : ℕ => deficit m / (m:ℝ)^2) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop T_atTop
  have h₂ := (tendsto_const_nhds (x := (48:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp T_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero,Function.comp_apply] using h₁.add h₂)
    (normalized_deficit.mono fun _ h => h.1) (normalized_deficit.mono fun _ h => h.2)

theorem real_ratio_one :
    Tendsto (fun m : ℕ => (d m:ℝ) / (m:ℝ)^2) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub relative_deficit_zero
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  dsimp only [deficit]
  rw [sub_div,div_self (by positivity)]
  ring

theorem algebraic_ratio_one :
    Tendsto (fun m : ℕ => (AlgebraicBoundary.D m:ℝ) / (m:ℝ)^2) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' real_ratio_one tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun m => div_le_div_of_nonneg_right
      (by exact_mod_cast d_le_D m) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hp : 0 < m := by omega
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (FiveUpper.D_lt_square hm).le)

theorem gap_ratio_zero :
    Tendsto (fun m : ℕ => (gap m:ℝ) / (m:ℝ)^2) atTop (𝓝 0) := by
  have h := algebraic_ratio_one.sub real_ratio_one
  rw [sub_self] at h
  apply h.congr
  intro m
  have he : (d m:ℝ) + gap m = AlgebraicBoundary.D m := by exact_mod_cast d_add_gap m
  rw [← he,add_div]
  ring

theorem relative_leading (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, deficit m * T m / (m:ℝ)^2 < 1 + ε := by
  have h := (tendsto_const_nhds (x := (48:ℝ))).div_atTop T_atTop
  filter_upwards [Geometric.window_eventually,normalized_deficit,
    h.eventually (gt_mem_nhds hε)] with m w hm hs
  have ht := w.t_pos
  calc
    _ = deficit m / (m:ℝ)^2 * T m := by ring
    _ ≤ (1/T m + 48/T m^2) * T m := mul_le_mul_of_nonneg_right hm.2 ht.le
    _ = 1 + 48/T m := by field_simp
    _ < _ := add_lt_add_right hs 1

end
end MultiplicationBudget.TaperedConstruction
