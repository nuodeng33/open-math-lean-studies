module

public import LogRank.ParityScale

/-! The rank itself grows fast enough to read the depth parameter of the tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open LogRankConjecture

theorem letters_floor (n : ℕ) : 2^n ≤ letters n := by
  have hs := side_pos n
  unfold letters alphabet
  apply (Nat.pow_le_pow_left (by decide : 2 ≤ 4) n).trans
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem lower_rate (n : ℕ) : n*2^n ≤ H (table n) := by
  have h : 2^(n*2^n) ≤ (commMatrix (table n)).rank := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (letters_floor n) _).trans (tensor_floor n _ (letters_pos n))
  have h' := height_mono (h.trans
    (le_max_left _ (Paths.signed (table n)).rank))
  rw [height,Nat.log_pow (by decide : 1 < 2)] at h'
  exact (Nat.le_succ _).trans h'

theorem higher_log (hn : 0 < n) : height (H (table n)) ≤ 9*n := by
  have hh : H (table n) ≤ 2^(6+n+n) := by
    rw [pow_add,pow_add]
    exact (actual_upper hn).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by decide : 40 ≤ 2^6) Nat.lt_two_pow_self.le))
  have he := height_mono hh
  rw [show height (2^(6+n+n)) = 6+n+n+1 by rw [height,Nat.log_pow (by decide : 1 < 2)]] at he
  omega

theorem letters_height (hn : 0 < n) : height (letters n)+1 ≤ 36*n := by
  have hh := height_mono ((Nat.le_mul_of_pos_left (letters n) (by decide : 0 < 7)).trans
    (letters_small hn))
  rw [show height (2^(16*(n+1))) = 16*(n+1)+1 by rw [height,Nat.log_pow (by decide : 1 < 2)]] at hh
  omega

end LogRank.ParityGrid
