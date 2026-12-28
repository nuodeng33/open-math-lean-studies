module

public import TaperedConstruction.Degree
public import Connections.UniformUpper

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open Filter SecondTerm AlgebraicBoundary FiveUpper
open BudgetAsymptotics.Circuit

/-- The cap r remains fixed when the requested polynomial has smaller degree. -/
theorem capped_through :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℕ,
      (m:ℝ)^2-leading m-48*scale m ≤ r ∧ r < m^2 ∧ Through m r := by
  filter_upwards [Geometric.window_eventually,eventually_ge_atTop 3] with m w hm
  have ru := w.through.le_boundary.1.trans_lt (d_lt_square hm)
  exact ⟨w.geometry.target,by linarith only [w.degree_bound],ru,w.through⟩

theorem real_evaluation :
    ∀ᶠ m : ℕ in atTop,
      ∀ p : ℝ[X], (p.natDegree:ℝ) ≤ (m:ℝ)^2-leading m-48*scale m →
        ∃ n ≤ m, Computes (inputs ℝ) n p := by
  filter_upwards [capped_through] with m h
  obtain ⟨r,hr,_,ht⟩ := h
  intro p hp
  obtain ⟨n,hn,prog⟩ := ht p (by exact_mod_cast hp.trans hr)
  exact ⟨n,hn,prog.computes⟩

theorem real_deficit :
    ∀ᶠ m : ℕ in atTop, 0 < deficit m ∧ deficit m ≤ leading m + 48*scale m := by
  filter_upwards [capped_through,eventually_ge_atTop 3] with m h hm
  obtain ⟨r,hr,_,ht⟩ := h
  have h₁ : (r:ℝ) ≤ d m := by exact_mod_cast ht.le_boundary.1
  exact ⟨deficit_positive hm,by unfold deficit;linarith only [h₁,hr]⟩

theorem algebraic_deficit :
    ∀ᶠ m : ℕ in atTop,
      0 < (m:ℝ)^2 - AlgebraicBoundary.D m ∧ (m:ℝ)^2 - AlgebraicBoundary.D m ≤ leading m + 48*scale m ∧
      (gap m:ℝ) < leading m + 48*scale m := by
  filter_upwards [real_deficit,eventually_ge_atTop 3] with m h hm
  have hd : (AlgebraicBoundary.D m:ℝ) < (m:ℝ)^2 := by exact_mod_cast D_lt_square hm
  have hg : (0:ℝ) ≤ gap m := by positivity
  rw [deficit_decomposition] at h
  exact ⟨by linarith,by linarith [h.2],by linarith [h.2]⟩

lemma expansion_error :
    ∀ᶠ m : ℕ in atTop, leading m ≤ expansion m + scale m := by
  have sq := T_atTop.eventually
    ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 2)).bound (by norm_num : (0:ℝ) < 1))
  filter_upwards [Geometric.window_eventually,sq] with m w h
  have ht := w.t_pos
  have hl := w.lead_positive
  have hh : V m ^ 2 ≤ T m := by
    simpa only [Real.norm_eq_abs,id_eq,one_mul,abs_of_nonneg (sq_nonneg (Real.logb 2 (T m))),
      abs_of_pos ht,V] using h
  have he : leading m = expansion m + scale m * ((V m)^2/(T m+V m)) := by
    unfold leading expansion scale
    field_simp
    ring
  rw [he]
  exact add_le_add_right (mul_le_of_le_one_right (by unfold scale; positivity)
    ((div_le_one hl).mpr (by linarith [w.log_nonneg]))) _

/-- Forward half of the two-term estimate, with explicit constants. -/
theorem expanded_deficit :
    ∀ᶠ m : ℕ in atTop, deficit m ≤ expansion m + 49*scale m := by
  filter_upwards [real_deficit,expansion_error] with m h g
  linarith only [h.2,g]

end
end MultiplicationBudget.TaperedConstruction
