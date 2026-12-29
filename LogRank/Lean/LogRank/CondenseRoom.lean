module

public import LogRank.CondenseMajor

/-! A sample of length two to the n controls costs up to n minus twice the bit length of n and ten more bits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem price (hn : c ≤ n) (hd : d ≤ 2^(c+1)) :
    cost c d ≤ (6*(n+1))*2^c := by
  have hp := Nat.two_pow_pos c
  have hh := Nat.mul_le_mul_right (2^c) (Nat.mul_le_mul_left 6 hn)
  rw [pow_succ] at hd
  have he : 6*(n+1) = 6*n+6 := by omega
  rw [he,add_mul]
  exact (cost_le _ _).trans (by omega)

theorem budget (hn : c+2*height n+10 ≤ n) (hd : d ≤ 2^(c+1)) :
    Room (2^n) c d (2^n/32) := by
  let z := cost c d
  have hh := price (show c ≤ n by omega) hd
  have ht : z + 16*((n+1+2)*z) < 2^(c+2*height n+9) := by
    have hm : 1+16*(n+1+2) < 50*(n+1) := by omega
    have hx : 0 < 6*(n+1)*2^c := by positivity
    have hs : n+1 ≤ 2^height n := lt_two_height _
    calc
      _ = (1+16*(n+1+2))*z := by ring
      _ ≤ (1+16*(n+1+2))*(6*(n+1)*2^c) := Nat.mul_le_mul_left _ hh
      _ < 50*(n+1)*(6*(n+1)*2^c) := Nat.mul_lt_mul_of_pos_right hm hx
      _ = 300*(n+1)^2*2^c := by ring
      _ ≤ 2^9*(2^height n)^2*2^c := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hs _))
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        congr 1
        omega
  have he : 2*2^(c+2*height n+9) ≤ 2^n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hn
  unfold Room
  rw [height,Nat.log_pow (by decide)]
  unfold z at ht
  omega

end LogRank.Condense
