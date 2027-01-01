import NodeSlantWords

namespace NodeSlant
noncomputable section

open Function

variable {g r : ℕ}

theorem row_pair (x : Tensor g r) {a b : Fin r} (h : a ≠ b)
    (i j : Fin g) (w : Word g r) :
    (∑ u, ∑ v, row x a i j (setTwo w a b u v) * row x b j i (setTwo w a b u v)) =
      x (setTwo w a b (f j) (e j)) * x (setTwo w a b (e i) (f i)) := by
  rw [Finset.sum_eq_single (e i)]
  · rw [Finset.sum_eq_single (e j)]
    · unfold row setTwo
      rw [update_of_ne h, update_self, update_self, ite_eq_left rfl, ite_eq_left rfl,
        update_comm h.symm, update_idem, update_idem]
    · intro v _ hv
      simp [row, setTwo, hv]
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    simp [row, setTwo, hu, h]
  · simp

theorem sum_ijw {α β : Type} [Fintype α] [Fintype β] (F : α → α → β → ℚ) :
    (∑ i, ∑ j, ∑ w, F i j w) = ∑ w, ∑ i, ∑ j, F i j w := by
  rw [Finset.sum_comm (f := fun w i => ∑ j, F i j w)]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)


def rowSum (x : Tensor g r) (a b : Fin r) : ℚ :=
  ∑ w, ∑ i, ∑ j, row x a i j w * row x b j i w

theorem sum_swap_two {α β : Type} [Fintype α] [Fintype β]
    (F : α → α → β → β → ℚ) :
    (∑ u, ∑ v, ∑ i, ∑ j, F u v i j) = ∑ i, ∑ j, ∑ u, ∑ v, F u v i j := by
  rw [sum_ijw (fun i j u => ∑ v, F u v i j)]
  exact Finset.sum_congr rfl fun u _ => (sum_ijw (fun i j v => F u v i j)).symm

theorem row_square (x : Tensor g r) (hx : Harmonic x) {a b : Fin r} (h : a ≠ b) :
    (Fintype.card (Letter g) : ℚ) * ((Fintype.card (Letter g) : ℚ) * rowSum x a b) =
      ∑ w, (∑ i, x (setTwo w a b (e i) (f i))) ^ 2 := by
  unfold rowSum
  rw [← sum_two a b]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sum_swap_two]
  simp_rw [row_pair x h]
  rw [Finset.sum_comm, ← Finset.sum_mul_sum, hx a b h w, sq]


theorem diag_term (x : Tensor g r) (a : Fin r) (w : Word g r) (i j : Fin g) :
     0 ≤ row x a i j w * row x a j i w := by
  by_cases hi : w a = e i
  · by_cases hj : w a = e j
    · have h : i = j := congrArg Prod.snd (hi.symm.trans hj)
      subst j
      exact mul_self_nonneg _
    · simp [row, hj]
  · simp [row, hi]

theorem rowSum_nonneg [NeZero g] (x : Tensor g r) (hx : Harmonic x) (a b : Fin r) :
    0 ≤ rowSum x a b := by
  by_cases h : a = b
  · subst b
    exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => diag_term x a w i j
  · have hp : 0 < (Fintype.card (Letter g) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    apply nonneg_of_mul_nonneg_right _ hp
    apply nonneg_of_mul_nonneg_right _ hp
    rw [row_square x hx h]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end NodeSlant
