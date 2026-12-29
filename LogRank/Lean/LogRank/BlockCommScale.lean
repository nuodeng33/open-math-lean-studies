module

public import LogRank.BlockCommProtocol

/-! The explicit bound is linear in the moment price and of fifth degree in the rank height. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockComm

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad ColumnCost
variable {s t l α β ρ γ : ℝ}


theorem bits_le (hh : 0 < h) (hk : 0 < k) : bits h k ≤ 388*h^3*k := by
  have hm : slots h k+1 ≤ 97*h*k := by
    unfold slots
    nlinarith only [Nat.mul_le_mul_right k hh,hk]
  have hx : h+1 ≤ 2*h := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul hx hm) hx).trans_eq (by ring)

theorem time_le (hr : height r ≤ h) (hk : 0 < k) (hq : q ≤ h) :
    time r h k q ≤ 4000000*h^4*k := by
  have hh := (height_pos r).trans_le hr
  have hx : h ≤ h^3*k := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ hk)
    simpa only [pow_one] using Nat.pow_le_pow_right hh (by decide : 1 ≤ 3)
  have hy := Nat.mul_le_mul_right k (Nat.pow_le_pow_right hh (by decide : 3 ≤ 4))
  have hu : width (q+1) 8 (bits h k) (height r+q+4)+1 ≤ 409*h^3*k := by
    unfold width
    have hu : height 8 = 4 := by decide
    have hd := bits_le hh hk
    linarith only [hd,hu,hx,hq,hr,hh]
  unfold time spend
  apply le_trans (b := q+1+1+128*(8*h)*8*(409*h^3*k))
  · gcongr
    omega
  linarith only [hh,hq,hx,hy]

theorem bound_le (hr : height r ≤ h) (hk : 0 < k) (hq : q ≤ h) :
    bound r h k q ≤ 65000000*h^5*k := by
  have hh := (height_pos r).trans_le hr
  have hx : h ≤ h^4*k := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ hk)
    simpa only [pow_one] using Nat.pow_le_pow_right hh (by decide : 1 ≤ 4)
  have hz : 0 < h^5*k := by positivity
  have ht := time_le hr hk hq
  unfold bound Cascade.price
  rw [pow_zero,Nat.sub_self,mul_zero,add_zero]
  apply le_trans (b := 2*h*(32000008*h^4*k)+3)
  · gcongr
    · omega
    linarith only [ht,hx,hr,hh]
  linarith only [hz]

end LogRank.BlockComm
