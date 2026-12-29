module

public import LogRank.SlotMixExample

/-! Bound the real rank including the cost of the two addresses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

theorem large (n : ℕ) : n < letters n := by
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 4*n))

theorem two (n : ℕ) : Fintype.card (SlotBases.D (4*n)) = 4*letters n^2 := by
  rw [SlotBases.card_D,mul_comm 2 (4*n+1),pow_mul,pow_succ (2:ℕ) (4*n),mul_pow,mul_comm]
  rfl

theorem below_limit (n : ℕ) : n < limit n := by
  have h : 1 ≤ slots n := slots_pos _
  have hl := large n
  rw [limit,two]
  have hh : 1 ≤ slots n * slots n := by simpa using Nat.mul_le_mul h h
  apply hl.trans_le
  apply Nat.le_succ_of_le
  apply le_trans _ (Nat.le_mul_of_pos_left _ hh)
  nlinarith only [hl, Nat.zero_le n]

theorem slot_top (n : ℕ) : slots n * n ≤ 2^21 * letters n := by
  unfold slots
  have h := Nat.div_mul_le_self (letters n) n
  have ht := large n
  rw [mul_assoc,add_mul,one_mul]
  norm_num
  omega

theorem size_bound (n : ℕ) : limit n * n^2 ≤ 2^45 * letters n^4 := by
  have hl := large n
  have hv : n^2 ≤ letters n^4 := (Nat.pow_le_pow_left hl.le 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [limit,two,add_mul,one_mul]
  calc
    _ = (slots n*n)^2 * (4*letters n^2) + n^2 := by ring
    _ ≤ (2^21*letters n)^2 * (4*letters n^2) + letters n^4 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (slot_top n) _)) hv
    _ = (2^44+1)*letters n^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end LogRank.SlotMix
