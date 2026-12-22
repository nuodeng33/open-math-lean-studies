module

public import ShiftProfiles.Pressure

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Slots

variable {K : Type} [Field K] [CharZero K] {P : Route K} {b m r n t i a l J B D : ℕ}
  {s : ℕ → ℕ} {A : ℕ → ℝ} {d : ℝ} {W : Space K}

structure Targets (m r a l J B D : ℕ) (d : ℝ) (A : ℕ → ℝ) : Prop where
  pay : D*(m+2+B) ≤ B*B
  pos : 0 < B
  length : 0 < l
  room : (2:ℝ)*B < d
  initial : ∀ y ≤ 2*l, A y ≤ a
  merge : ∀ y ≤ J, 2*l < y → ∃ h : ℕ, h ≤ r ∧ A y ≤ (D:ℝ)*((h:ℝ)+1) ∧
    ∀ u v : ℕ, 2*(y-l) ≤ u+v+2 →
      A y ≤ A u + (1-(h:ℝ)/(r+1))*A v - h

omit [CharZero K] in
lemma base_score {y : ℕ} (valid : P.Valid b n) (ht : t ≤ n) (hw : W ≤ P.V t)
    (many : deficit t W+B < count s a t y) (r : ℕ) : (a:ℝ) ≤ score W r := by
  have nz := (enough_rank valid ht hw (inside s a t y) many).2
  have fs := ((history_bound (valid.history ht)).mono hw).finite
  have le := anti s a t (Nat.zero_le y)
  rw [count_zero] at le
  unfold deficit at many
  have dim : a+1 ≤ finrank K W := by omega
  apply le_trans _ (score_base fs nz _)
  exact (le_sub_iff_add_le).mpr (by exact_mod_cast dim)

theorem uniform (valid : P.Valid b n) (hn : n ≤ m) (target : Targets m r a l J B D d A)
    (assign : Assigned s (P.loss ⊤) a l d t) (cap : Capped s a t J)
    (it : i ≤ t) (in' : i ≤ n) (hw : W ≤ P.V i) {y : ℕ} (yj : y ≤ J)
    (many : deficit i W+B < count s a i y) : A y ≤ score W r := by
  induction i using Nat.strong_induction_on generalizing W y with
  | ind i ih =>
    rcases le_or_gt y (2*l) with small|big
    · exact (target.initial y small).trans (base_score valid in' hw many r)
    by_contra! miss
    obtain ⟨h,le,scale,join⟩ := target.merge y yj big
    obtain ⟨j,hj,U,V,split⟩ := branch valid hn in' hw (inside s a i y) many target.pay
      target.pos le scale miss
    obtain ⟨ji,aj,sy⟩ := Slots.mem.mp hj
    have jt := ji.trans_le it
    have one := split.one
    have two := split.two
    have sum := split.total
    rw [prior_count ji.le] at one two sum
    obtain ⟨u,v,uj,vj,first,second,pair⟩ := assign.predecessors target.length target.room
      aj jt (cap.before jt.le) big.le sy one two sum
    have hu := ih j ji jt.le (ji.le.trans in') split.left uj.le first
    have hv := ih j ji jt.le (ji.le.trans in') split.right vj.le second
    have coef : 0 ≤ 1-(h:ℝ)/(r+1) := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith [show (h:ℝ) ≤ r by exact_mod_cast le]
    exact miss.not_ge ((join _ _ pair).trans ((sub_le_sub (add_le_add hu (mul_le_mul_of_nonneg_left hv coef)) le_rfl).trans
      split.score_le))

end
end MultiplicationBudget.ShiftProfiles
