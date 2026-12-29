module

public import LogRank.FrontierJoint

/-! On a very short side the other side loses few bits and must be long compared to the rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem width_pow (n : ℕ) : n+2 ≤ 2^width n := by
  have h := lt_two_height n
  unfold width
  rw [pow_add]
  omega

theorem Window.expensive_side (hw : Window n k t)
    (ha : a < (n+2)*k) (hm : 2^n*t ≤ a*u) :
    2^n ≤ 2^(2*width n)*u := by
  have h₁ : k ≤ 2^width n * t := hw.near.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (by unfold width;omega)))
  have h₂ := ha.le.trans (Nat.mul_le_mul (width_pow n) h₁)
  have ht := hw.big
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<t)
  apply hm.trans ((Nat.mul_le_mul_right _ h₂).trans _)
  rw [two_mul,pow_add]
  exact le_of_eq (by ring)

theorem Window.unbalanced (hw : Window n k t) (hs : 4*width n < lost n k)
    (ha : a < (n+2)*k) (hm : 2^n*t ≤ a*u) :
    lost n u ≤ 2*width n ∧ (n+2)*k ≤ u := by
  have h := hw.expensive_side ha hm
  have hl := shift_loss (n := n) h
  rw [show lost n (2^n) = 0 by rw [lost,Nat.log_pow (by decide),Nat.sub_self]] at hl
  refine ⟨by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2*width n))
  apply le_trans _ h
  have ht : 2*width n+(width n+height k) ≤ n := by unfold lost at hs;unfold height;omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (width_pow n) (lt_two_height k).le)

end LogRank.Frontier
