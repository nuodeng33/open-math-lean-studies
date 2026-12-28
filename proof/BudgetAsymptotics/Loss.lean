module

public import BudgetAsymptotics.Placement

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


variable {m : ℕ} {i : Fin 8}

lemma Room.rep_le (h : Room m i) : repeats m i ≤ m := by
  have h₀ := h.chain_cost
  have h₁ : 1 ≤ S m := by unfold S; exact Nat.succ_le_of_lt (by positivity)
  have h₂ := Nat.mul_le_mul_right (repeats m i) h₁
  rw [Nat.one_mul,← A] at h₂
  omega

lemma Room.initial_le (h : Room m i) :
    max (maxInitial i * M₀ m i) (n₇ m i) ≤ 256 * m := by
  have hu := h.chain_cost
  have hn : n₇ m i ≤ U m i := Nat.le_add_right _ _
  have ha := (width_capacity h.phase_large h.selected).2
  have hp : 1 ≤ u i := (profile_width i 6).1
  have hm : M₀ m i ≤ m := by
    have h' := Nat.mul_le_mul_right (M₀ m i) hp
    rw [Nat.one_mul] at h'
    omega
  have hi : maxInitial i ≤ (table i).cap := by
    apply Finset.sup_le
    intro j hj
    exact ((template_count i).2.2 ⟨j, Finset.mem_range.mp hj⟩).2
  exact max_le (Nat.mul_le_mul (hi.trans (profile_bounds i).2.1) hm) (by omega)

lemma Room.W_width (h : Room m i) : W m i + repeats m i ≤ 8*(q m * m) := by
  have hd : depth m - 6 ≤ 2 * q m := by
    have h₁ := h.depth_upper
    have h₂ := h.grid_large
    rw [← q_cast] at h₂
    have h₃ : (depth m:ℝ) ≤ 2 * q m + 6 := by linarith
    have h₄ : depth m ≤ 2 * q m + 6 := by exact_mod_cast h₃
    omega
  have hq : 256 ≤ q m := by
    have he := h.big.trans h.grid_large
    rw [← q_cast] at he
    exact_mod_cast he
  have hu := h.chain_cost
  have hz : ∀ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z ≤ 3*m := by
    intro z hz
    have hm := Nat.mul_le_mul_right (A m i) (Finset.mem_range.mp hz).le
    unfold U at hu
    unfold stepWidth
    omega
  have hw := Finset.sum_le_card_nsmul _ _ _ hz
  rw [Finset.card_range,smul_eq_mul] at hw
  have h₁ := Nat.mul_le_mul_right m hq
  have h₂ := Nat.mul_le_mul_right (3*m) hd
  rw [W]
  linarith only [h.initial_le,h.rep_le,hw,h₁,h₂,Nat.zero_le m]

lemma Room.row_error (h : Room m i) :
    rows m * repeats m i * (W m i + repeats m i) * q m ≤ 4 * m ^ 2 := by
  have hq : 1 ≤ q m := q_pos m
  have h₁ := Nat.mul_le_mul_left (rows m * repeats m i) h.W_width
  have h₂ := Nat.mul_le_mul_right (q m) h₁
  have h₃ := Nat.mul_le_mul_right (4*m) (show A m i ≤ m by have := h.chain_cost; omega)
  have h₄ := Nat.mul_le_mul_right (8 * repeats m i * m) (Nat.pow_le_pow_right hq (show 5 ≤ 6 by decide))
  unfold A S at h₃
  unfold rows q at h₂ h₄ ⊢
  linarith only [h₂,h₃,h₄]

theorem Room.placement_loss (h : Room m i) :
    B m i ≤ R m i ∧ (R m i - B m i) * q m ≤ 9 * m ^ 2 := by
  obtain ⟨hb,hr⟩ := h.R_bounds
  refine ⟨hb,?_⟩
  have hq : q m ≤ m := by
    have he := h.grid_small
    rw [← q_cast] at he
    exact_mod_cast he
  have ha := h.starting.2.2.1
  have hu := h.chain_cost
  have h₁ := Nat.mul_le_mul (show A₀ m i ≤ m by omega) hq
  have h₂ := h.cap_square
  rw [← h.beta_mul] at h₂
  have h₃ := Nat.mul_le_mul_right (q m) hr
  rw [Nat.sub_mul]
  have hh : B m i * q m ≤ R m i * q m := Nat.mul_le_mul_right _ hb
  have h₄ : R m i * q m ≤ B m i * q m + 9 * m ^ 2 := by
    linarith only [h₁,h₂,h₃,h.row_error]
  omega

end
end MultiplicationBudget.BudgetAsymptotics.Segment
