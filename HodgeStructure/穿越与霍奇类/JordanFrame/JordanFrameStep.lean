import JordanFrameGraph

namespace JordanFrame

def move (n k d i : ℕ) :=
  if d=0 then i else if i+d<k then i+d else n

def back (n k i : ℕ) := if 0 < i ∧ i < k then i-1 else n

variable (R : Type*) [CommRing R] {k n : ℕ}

theorem move_safe (d : ℕ) : Stays n (move n k d) := by
  intro j h
  unfold move
  split_ifs <;> omega

theorem back_safe (h : k≤n) : Stays n (back n k) := by
  intro j hj
  unfold back
  split_ifs <;> omega

theorem move_power (h : k≤n) (d : ℕ) :
    (graph R n (move n k 1))^d = graph R n (move n k d) := by
  induction d with
  | zero =>
    rw [pow_zero,← chain_id]
    apply chain_eq
    intro j _
    simp [move]
  | succ d ih =>
    rw [pow_succ',ih,chain_law R (move_safe _)]
    apply chain_eq
    intro j hj
    by_cases h0 : d=0
    · subst d
      simp [move]
    · by_cases hl : j+d < k
      · simp only [Function.comp_apply,move,ite_eq_right h0,ite_eq_left hl,
          Nat.succ_ne_zero,ite_false,← Nat.add_assoc]
      · simp [Function.comp_apply,move,h0,hl,show ¬ n+1<k by omega,show ¬ j+(d+1)<k by omega]

theorem move_zero (h : k≤n) (hk : 1≤k) :
    (graph R n (move n k 1))^k = 0 := by
  rw [move_power R h]
  apply chain_empty
  intro j _
  unfold move
  split_ifs <;> omega

end JordanFrame
