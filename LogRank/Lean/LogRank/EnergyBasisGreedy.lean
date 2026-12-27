module

public import LogRank.EnergyBasisProjection

/-! A rank budget t supplies simultaneous row error at most
C times the total column energy divided by t+1. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Energy

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- At most t rank-one corrections suffice if the initial energy is
at most (t+1)s. All rows satisfy the resulting bound at once. -/
theorem greedy (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ)
    (t : ℕ) {C s : ℝ} (hs : 0 ≤ s) (hu : ∀ x, ∑ z, (U x z)^2 ≤ C)
    (hv : total V ≤ ((t : ℝ)+1)*s) :
    ∃ L : Matrix X Y ℝ, L.rank ≤ A.rank+t ∧
      ∀ x, ∑ y, ((A + U*V) x y - L x y)^2 ≤ C*s := by
  induction t generalizing A V with
  | zero =>
    refine ⟨A,le_rfl,fun x => ?_⟩
    simp only [Matrix.add_apply,add_sub_cancel_left]
    by_contra! hx
    obtain ⟨_,V',_,_,he⟩ := step A U V hs x (hu x) hx
    rw [Nat.cast_zero,zero_add,one_mul] at hv
    exact (not_lt_of_ge (le_add_of_nonneg_left (total_nonneg V'))) (he.trans_le hv)
  | succ t ih =>
    by_cases hsmall : ∀ x, ∑ y, ((U*V) x y)^2 ≤ C*s
    · refine ⟨A,Nat.le_add_right _ _,fun x => ?_⟩
      simpa only [Matrix.add_apply,add_sub_cancel_left] using hsmall x
    push Not at hsmall
    obtain ⟨x,hx⟩ := hsmall
    obtain ⟨A',V',ha,he,ht⟩ := step A U V hs x (hu x) hx
    have hv' : total V' ≤ ((t : ℝ)+1)*s := by
      rw [Nat.cast_succ,add_mul,one_mul] at hv
      exact le_of_add_le_add_right (ht.le.trans hv)
    obtain ⟨L,hL,h⟩ := ih A' V' hv'
    rw [← he]
    exact ⟨L,by omega,h⟩

/-- Use any available bound on the total sum of squared norms of
the columns. The threshold need not be an integer. -/
theorem greedy_total (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ)
    (t : ℕ) {C D : ℝ} (hu : ∀ x, ∑ z, (U x z)^2 ≤ C) (hv : total V ≤ D) :
    ∃ L : Matrix X Y ℝ, L.rank ≤ A.rank+t ∧
      ∀ x, ∑ y, ((A + U*V) x y - L x y)^2 ≤ C*D / ((t : ℝ)+1) := by
  have hp : (0 : ℝ) < (t : ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  rw [mul_div_assoc]
  exact greedy A U V t (div_nonneg ((total_nonneg V).trans hv) hp.le) hu
    (by rw [mul_div_cancel₀ _ hp.ne']; exact hv)

/-- Unit squared norm for every column bounds the total energy by
the number of columns. -/
theorem total_le_card (V : Matrix Z Y ℝ) (hv : ∀ y, ∑ z, (V z y)^2 ≤ 1) :
    total V ≤ (Fintype.card Y : ℝ) := by
  simpa only [total,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_le_card_nsmul Finset.univ (fun y => ∑ z, (V z y)^2) 1 (fun y _ => hv y)

end LogRank.Energy
