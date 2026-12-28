module

public import LogRank.AlphabetGrowth

/-! Charge all successive enlargements to the final word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


variable {s : ℕ}

theorem length_eq (j k : ℕ) : lastLength j k = 4^j*k := by
  induction j generalizing k with
  | zero => simp [lastLength]
  | succ j ih => rw [lastLength,ih,pow_succ,Nat.mul_assoc]

theorem work_le (j k : ℕ) : work j k + k ≤ lastLength j k := by
  induction j generalizing k with
  | zero => simp [work,lastLength]
  | succ j ih =>
    rw [work,lastLength]
    have := ih (4*k)
    omega

theorem two_k_le (h : lastLength (j+1) k ≤ s) : 2*k ≤ s := by
  rw [lastLength] at h
  have := work_le j (4*k)
  omega

theorem bound_alphabet (h : lastLength j k ≤ s) (c : ℕ) :
    liftedSize j k c + 1 ≤ (c+1)*(2^(2*s+4))^(work j k) := by
  induction j generalizing k c with
  | zero => simp [liftedSize,work]
  | succ j ih =>
    have hd := two_k_le h
    rw [liftedSize,work,pow_add,← Nat.mul_assoc]
    apply (ih h _).trans
    apply Nat.mul_le_mul_right
    apply (rounds_jump _ _ _).trans
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _)

theorem alphabet_room (h : lastLength j k ≤ s) (hc : c ≤ s) (hb : 2^limit s ≤ b) :
    liftedSize j k c ≤ b := by
  have hw : work j k ≤ s := le_trans (by omega : work j k ≤ work j k + k)
    ((work_le j k).trans h)
  apply (Nat.le_succ _).trans ((bound_alphabet h c).trans ?_)
  apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (by positivity) hw))
  rw [← pow_mul,← pow_add]
  exact room_power hb ((Nat.add_le_add_right (Nat.succ_le_succ hc) _).trans (power_price s))

theorem factorial_room (hk : k ≤ s) (hb : 2^limit s ≤ b) : k.factorial ≤ b := by
  apply (Nat.factorial_le hk).trans
  apply (Nat.factorial_le_pow s).trans
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  rw [← pow_mul]
  apply room_power hb
  apply le_trans _ (power_price s)
  nlinarith

end LogRank.Rounds
