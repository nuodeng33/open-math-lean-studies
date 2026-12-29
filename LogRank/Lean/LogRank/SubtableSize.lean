module

public import LogRank.SubtableRare

/-! An explicit sample size with room for revealing a bounded list of positions at every leaf. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

def width (n c : ℕ) := 256*(n+1)*(c+height n+1)*2^c

theorem width_log (n c : ℕ) :
    height (width n c) ≤ 9+2*c+2*height n := by
  have hh : n+1 ≤ 2^height n := lt_two_height _
  have hk : width n c < 2^(9+2*c+2*height n) := by
    have ht : 256*(n+1)*(c+height n+1)*2^c <
        256*(2^height n)*(2^(c+height n+1))*2^c := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_le_of_lt
        (Nat.mul_le_mul_left 256 hh) Nat.lt_two_pow_self (by positivity)) (Nat.two_pow_pos _)
    apply ht.trans_eq
    rw [show 256 = (2:ℕ)^8 by decide,← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by unfold width;positivity) hk)

theorem room (n c : ℕ) :
    (n+1)*2^c + 16*(width n c/32 + bits (width n c) (n+1) c) < width n c := by
  have hh := width_log n c
  have hp := height_pos n
  have ht : (n+1) + 16*(2+height (width n c)*(n+1)) < 128*(n+1)*(c+height n+1) := by
    nlinarith only [Nat.mul_le_mul_right (n+1) hh,
      Nat.mul_le_mul_right (n+1) (show 1 ≤ c+height n by omega),
      show 1 ≤ (c+height n)*(n+1) from Nat.mul_pos (by omega) (by omega)]
  have hs : (n+1)*2^c+16*bits (width n c) (n+1) c < 128*(n+1)*(c+height n+1)*2^c := by
    simpa only [bits,add_mul,mul_assoc] using
      Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos c)
  have he : width n c = 2*(128*(n+1)*(c+height n+1)*2^c) := by unfold width;ring
  omega

end LogRank.Subtable
