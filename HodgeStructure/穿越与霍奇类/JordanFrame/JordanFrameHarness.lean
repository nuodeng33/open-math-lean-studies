import JordanFrameBridge

namespace JordanFrame

variable (R : Type*) [CommRing R] {k : ℕ}

theorem split_cases {f g : ℕ → ℕ}
    (h : ∀ j, j<k → (f j=j ∧ k≤g j) ∨ (k≤f j ∧ g j=j)) :
    graph R k f + graph R k g = 1 := by
  rw [← chain_id]
  ext i j
  rw [Matrix.add_apply,entry,entry,entry,id_eq]
  rcases h _ j.isLt with ⟨a,b⟩|⟨a,b⟩
  · rw [a,ite_eq_right (show g j ≠ i.val by omega),add_zero]
  · rw [b,ite_eq_right (show f j ≠ i.val by omega),zero_add]

theorem left_split (hk : 2≤k) :
    graph R (k+1) (move (k+1) k 1) * graph R (k+1) (back (k+1) k) +
    graph R (k+1) (rev k) * graph R (k+1) (go k) = 1 := by
  rw [chain_law R (move_safe _),chain_law R rev_safe]
  apply split_cases
  intro j hj
  have h0 : ¬ k+1+1 < k := by omega
  by_cases hz : j=0
  · right
    simp [hz,h0,back,move,rev,go]
  by_cases he : j=k
  · right
    simp [he,h0,back,move,rev,go,show k≠0 by omega, show k-1≠k by omega]
  · left
    simp [back,move,rev,go,hz,he,show 0<j by omega,show j<k by omega,
      Nat.sub_add_cancel (show 1≤j by omega)]
    split_ifs <;> omega

theorem right_split (hk : 2≤k) :
    graph R (k+1) (back (k+1) k) * graph R (k+1) (move (k+1) k 1) +
    graph R (k+1) (go k) * graph R (k+1) (rev k) = 1 := by
  rw [chain_law R (back_safe (by omega)),chain_law R go_safe]
  apply split_cases
  intro j hj
  by_cases ha : j=k
  · right
    simp [ha,back,move,go,rev]
  by_cases hb : j=k-1
  · right
    simp [hb,back,move,go,rev,show k-1≠k by omega,show k≠0 by omega,
      Nat.sub_add_cancel (show 1≤k by omega)]
  · left
    simp [ha,hb,back,move,go,rev,show j+1<k by omega]

end JordanFrame
