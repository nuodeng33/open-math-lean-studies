module

public import LogRank.LocalMargin

/-!
The logarithms use the original real rank of the bit matrix,
even if the feature dimension of a separating family is larger.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {B a R : ℕ}

def perStep (B a n : ℕ) := a + 128*B*(n+3) + n + 8

theorem height_level (n : ℕ) : height (2^n+1) ≤ n+2 := by
  have hd : 2^n+1 < 2^(n+2) := by
    rw [pow_add]
    have := Nat.two_pow_pos n
    omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero (2^n)) hd)

theorem allowance_le (B a n : ℕ) : allowance a B (2^n+1) ≤ perStep B a n := by
  have hh := height_level n
  have hp := Nat.mul_le_mul_left B hh
  unfold allowance charge exponent perStep
  rw [Nat.mul_add B] at hp
  rw [Nat.mul_add (128*B),Nat.mul_add (64*B),Nat.mul_assoc 128,Nat.mul_assoc 64]
  omega

theorem class_levels (hb : 0 < B) (a n : ℕ) :
    ClassCost B a (2^n+1) (n*perStep B a n+4) := by
  induction n with
  | zero =>
    intro X Y _ _ f _ hf
    exact (computes_rank_succ f).weaken (by omega)
  | succ n ih =>
    intro X Y _ _ f h hf
    by_cases hr : 4 ≤ 2^(n+1)+1
    case neg => exact (computes_rank_succ f).weaken (by omega)
    have he : (2^(n+1)+1+1)/2=2^n+1 := by rw [pow_succ]; omega
    have hm : perStep B a n ≤ perStep B a (n+1) := by
      unfold perStep
      rw [add_assoc n 1 3,show 1+3=3+1 by decide,← add_assoc n 3 1,Nat.mul_succ (128*B) (n+3)]
      omega
    have hx := Nat.mul_le_mul_left n hm
    have ht := allowance_le B a (n+1)
    exact (stage (a := a) (c := n*perStep B a n+4) hb hr (by rw [he]; exact ih) _ _ f h hf).weaken (by
      rw [Nat.succ_mul n]
      omega)

def total (B a r : ℕ) := height r*perStep B a (height r)+4

theorem Available.protocol (h : Available f B a) (hb : 0 < B) :
    Computes f (total B a (bitMatrix f).rank) :=
  class_levels hb a (height (bitMatrix f).rank) _ _ f h
    ((lt_two_height _).le.trans (Nat.le_succ _))

theorem Separates.protocol (h : Separates f B) (hb : 0 < B) :
    Computes f (total B 0 (bitMatrix f).rank) :=
  h.available.protocol hb

end LogRank.SignTest
