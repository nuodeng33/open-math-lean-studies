module

public import LogRank.FrontierCost

/-! Discrete logarithms of both side losses on a rectangle with many entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem log_order (ha : a ≤ 2^n) : Nat.log 2 a ≤ n := by
  have h := Nat.log_mono_right (b := 2) ha
  rwa [Nat.log_pow (by decide)] at h

theorem side_lb (ha : 2^n*t ≤ a*u) (hu : u ≤ 2^n) : t ≤ a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  exact ha.trans (by rw [mul_comm];exact Nat.mul_le_mul_right _ hu)

theorem sum_loss (ha : a ≤ 2^n) (hu : u ≤ 2^n) (hm : 2^n*2^b ≤ a*u) :
    lost n a + lost n u ≤ n-b+1 := by
  have ha' := log_order ha
  have hu' := log_order hu
  have hs : 2^n*2^b < 2^height a * 2^height u := hm.trans_lt
    ((Nat.mul_le_mul_right u (lt_two_height a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (lt_two_height u) (Nat.two_pow_pos _)))
  rw [← pow_add,← pow_add] at hs
  have hx := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hs
  unfold height at hx
  unfold lost
  omega

theorem shift_loss (hh : k ≤ 2^h * a) :
    lost n a ≤ lost n k + h := by
  have ht := hh.trans_lt (Nat.mul_lt_mul_of_pos_left (lt_two_height a) (Nat.two_pow_pos h))
  rw [← pow_add] at ht
  by_cases hk : k = 0
  · simp [lost,hk];omega
  have hp := Nat.log_lt_of_lt_pow hk ht
  unfold height at hp
  unfold lost
  omega

theorem miss (hh : k ≤ 2^h * 2^b) : n-b ≤ lost n k + h := by
  rw [← pow_add] at hh
  have := log_order hh
  unfold lost
  omega

end LogRank.Frontier
