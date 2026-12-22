module

public import StructureCompetition.Spacing.Optimum

/-!
# Discrepancy of the empirical distribution

At a target x the prefix may include one extra edge and so may the
suffix. The term (1+δ)/k pays for that edge. The normalization in the
empirical distribution uses the actual menu size r.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

variable {c₀ c d : ℝ} {G : ℝ → ℝ → ℝ} {k : ℕ} {m : Menu} {δ : ℝ}

private lemma portion {A : ℝ} {j r : ℕ} (hd : 0 ≤ δ)
    (hr : 0 < r) (hj : j ≤ r) (hk : r ≤ k)
    (h : (k:ℝ)*A ≤ ((j:ℝ)+1)*(1+δ)) :
    A ≤ (j:ℝ)/r + δ + (1+δ)/k := by
  have kr : (r:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (0:ℝ) < r := by positivity
  have kp := rp.trans_le kr
  have jk : (j:ℝ) ≤ k := by exact_mod_cast hj.trans hk
  refine le_trans (b := (j:ℝ)/k + δ + (1+δ)/k) ?_
    (add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) rp kr) le_rfl) le_rfl)
  apply (mul_le_mul_iff_of_pos_left kp).mp
  rw [mul_add, mul_add, mul_div_cancel₀ _ kp.ne', mul_div_cancel₀ _ kp.ne']
  linarith [mul_le_mul_of_nonneg_right jk hd]

lemma Menu.countLE_negative (M : Menu) {x : ℝ} (hx : x < 0) : M.countLE x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨h, ht⟩ := Finset.mem_filter.mp hi
  have h' := Finset.mem_range.mp h
  exact hx.not_ge ((M.node_mem (by omega : i+1 ≤ M.r+1)).1.trans ht)

lemma Menu.countLE_one_le (M : Menu) {x : ℝ} (hx : 1 ≤ x) : M.countLE x = M.r := by
  have h : (Finset.range M.r).filter (fun i => M.node (i+1) ≤ x) = Finset.range M.r := by
    apply Finset.filter_true_of_mem
    intro i hi
    have h' := Finset.mem_range.mp hi
    exact (M.node_mem (by omega : i+1 ≤ M.r+1)).2.trans hx
  rw [Menu.countLE, h, Finset.card_range]

namespace MassBound

variable (h : MassBound k (G d) δ m) (hf : Family c₀ G) (hs : IsLevel c₀ G c)
  (hcd : c < d) (hd : 0 ≤ δ) (hr : 0 < m.r) (hk : m.r ≤ k)
include h hf hs hcd hd hr hk

omit hf hs hcd hr in
lemma ratio_error (hk' : 0 < k) :
    |(m.r:ℝ)/k - 1| ≤ 1 - total (G d) + δ + (1+δ)/k := by
  have kp : (0:ℝ) < k := by positivity
  have hm : (m.r:ℝ) ≤ k := by exact_mod_cast hk
  have hi := h.whole
  have hle : total (G d) ≤ (m.r:ℝ)/k + δ + (1+δ)/k := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    rw [mul_add, mul_add, mul_div_cancel₀ _ kp.ne', mul_div_cancel₀ _ kp.ne']
    linarith [mul_le_mul_of_nonneg_right hm hd]
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one kp).mpr hm))]
  linarith

lemma empirical_error_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |m.empirical x - cumulative (G c) x| ≤ 1 - total (G d) + δ + (1+δ)/k := by
  obtain ⟨hl, hu⟩ := h.prefix_suffix (hf.positive (hs.1.trans hcd)) hx
  have hj := m.countLE_le x
  have hp := portion hd hr hj hk hl
  have hq := portion (A := total (G d) - cumulative (G d) x) hd hr
    (Nat.sub_le m.r (m.countLE x)) hk (by rwa [Nat.cast_sub hj])
  rw [Nat.cast_sub hj, sub_div, div_self (by positivity : (m.r:ℝ) ≠ 0)] at hq
  have h1 := hf.sub_cumulative_anti hs.1 hcd.le unit_left hx hx.1
  have h2 := hf.sub_cumulative_anti hs.1 hcd.le hx unit_right hx.2
  rw [cumulative_zero, cumulative_zero] at h1
  have hs' := hs.2
  unfold total at *
  rw [Menu.empirical, abs_le]
  constructor <;> linarith

lemma empirical_error (x : ℝ) :
    |m.empirical x - distribution (G c) x| ≤ 1 - total (G d) + δ + (1+δ)/k := by
  have hdef : 0 ≤ 1 - total (G d) :=
    sub_nonneg.mpr ((hf.anti hs.1 (hs.1.trans hcd) hcd).le.trans_eq hs.2)
  have hn : 0 ≤ 1 - total (G d) + δ + (1+δ)/k := by positivity
  unfold distribution
  rcases lt_or_ge x 0 with hx|hx
  · rw [max_eq_left hx.le, min_eq_right zero_le_one, Menu.empirical, m.countLE_negative hx,
      Nat.cast_zero, zero_div, cumulative_zero, sub_self, abs_zero]
    exact hn
  rw [max_eq_right hx]
  rcases le_total x 1 with h₁|h₁
  · rw [min_eq_right h₁]
    exact h.empirical_error_unit hf hs hcd hd hr hk ⟨hx, h₁⟩
  · rw [min_eq_left h₁, Menu.empirical, m.countLE_one_le h₁, div_self (by positivity),
      show cumulative (G c) 1 = 1 from hs.2, sub_self, abs_zero]
    exact hn

end MassBound

end StructureCompetition.Spacing
