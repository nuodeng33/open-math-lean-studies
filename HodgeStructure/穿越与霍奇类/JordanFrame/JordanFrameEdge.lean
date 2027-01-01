import JordanFrameTrace

namespace JordanFrame

variable (R : Type*) [CommRing R] {k a : ℕ}

theorem edge_trace (hk : 2 ≤ k) :
    Matrix.trace (graph R k (edge k) * graph R k (move k k 1)) = 1 := by
  rw [chain_law R (edge_safe hk),Matrix.trace]
  let z : Fin k := ⟨0,by omega⟩
  rw [Finset.sum_eq_single z]
  · simp [Matrix.diag_apply,entry,edge,move,z,show 1<k by omega]
  · intro i _ hi
    have h : i.val ≠ 0 := fun h => hi (Fin.ext h)
    clear hi z
    have hm : move k k 1 i.val ≠ 1 := by
      have h₁ : i.val+1 ≠ 1 := fun h₁ => h (Nat.succ.inj h₁)
      have h₂ : k ≠ 1 := by omega
      by_cases e : i.val+1 < k
      · simp only [move, e, ite_eq_left, Nat.one_ne_zero,ite_false]
        exact h₁
      · simp [move, e, h₂]
    have hj : k ≠ i.val := (Nat.ne_of_lt i.isLt).symm
    simp [Matrix.diag_apply,entry,edge,hm,hj]
  · simp

theorem edge_term (hk : 2≤k) (ha : k+2 ≤ a) (i : ℕ) :
    (graph R k (move k k 1))^i * graph R k (edge k) *
      (graph R k (move k k 1))^(a-1-i) = 0 := by
  rw [move_power R le_rfl,move_power R le_rfl,mul_assoc,
    chain_law R (edge_safe hk),chain_law R (move_safe _)]
  apply chain_empty
  intro j hj
  simp only [Function.comp_apply,move,edge]
  split_ifs <;> omega

theorem factor_case (hk : 2 ≤ k) :
    graph R (k+1) (move (k+1) k 1) * graph R (k+1) (back (k+1) k) +
    graph R (k+1) (rev k) * graph R (k+1) (go k) =
    graph R (k+1) (back (k+1) k) * graph R (k+1) (move (k+1) k 1) +
    graph R (k+1) (go k) * graph R (k+1) (rev k) :=
  (left_split R hk).trans (right_split R hk).symm

end JordanFrame
