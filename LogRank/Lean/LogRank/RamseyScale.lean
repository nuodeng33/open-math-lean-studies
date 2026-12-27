module

public import LogRank.RamseySize

/-! An integer form of the rank bound at a depth with width
between the target and six times the target. Both edge colors are controlled simultaneously. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

variable {l : ℕ}

theorem fit_depth (N : ℕ) :
    ∃ n, 0 < n ∧ homogeneousSize N ≤ width n ∧ width n ≤ 6*homogeneousSize N := by
  let m := homogeneousSize N
  have h₀ : 2 ≤ m := Nat.mul_le_mul_left 2 (halfSize_pos _)
  have hp : forbidden 0 ≤ 2*m := by rw [show forbidden 0=2 by decide]; omega
  obtain ⟨k,_,ha,hb⟩ := window_depth hp
  unfold forbidden at ha hb
  refine ⟨k+1,Nat.succ_pos _,by omega,?_⟩
  change width (k+1) ≤ 6*m
  apply le_trans _ (Nat.mul_le_mul_left 6 (show width k ≤ m by omega))
  rw [width,width,pow_succ]
  nlinarith only [Nat.mul_le_mul_left (3^k) (show k+1+1 ≤ 2*(k+1) by omega)]

theorem agree_price (hn : 0 < n) :
    2*((7*alphabet n (width n) (n+1))^(2^n)+1)^2 ≤ 2^(17*(n+1)*2^n) := by
  let a := 7*alphabet n (width n) (n+1)
  have hp : 0 < a := Nat.mul_pos (by decide)
    (alphabet_pos _ _ (by unfold width; positivity))
  have hr : a^(2^n)+1 ≤ 2*a^(2^n) := by have := pow_pos hp (2^n); omega
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr 2)).trans
  rw [mul_pow 2,mul_left_comm]
  have he : (a^(2^n))^2 ≤ 2^(14*(n+1)*2^n) := rank_bits hn
  have hm : 2^2*(2*(a^(2^n))^2) ≤ 2^3*2^(14*(n+1)*2^n) := by
    apply le_trans _ (Nat.mul_le_mul_left (2^3) he)
    exact le_of_eq (by ring)
  apply hm.trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh := Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos n)
  nlinarith only [show 1 ≤ (n+1)*2^n from hh]

end LogRank.FourTree
