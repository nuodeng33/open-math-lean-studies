module

public import LogRank.TunedScreen

/-! The sampled input length, the number of live columns and the final communication overhead fit simultaneously. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open LogRank.Grid

theorem live (hb : 32 ≤ b) (hr : r ≤ 2^(b^3)) :
    4*2^(b^1029)*side (2*r) (depth b) ≤ cols b := by
  have hd : depth b ≤ 2^(b*3240) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  calc
    _ = 2^7*2^(b^1029)*r*depth b := by unfold side; ring
    _ ≤ 2^7*2^(b^1029)*2^(b^3)*2^(b*3240) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hd
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_add,cols]
      apply Nat.pow_le_pow_right (by decide)
      have h : 32^3*b ≤ b^1029 := (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hb 3)).trans
        ((pow_succ b 3).symm.le.trans (mono_exp hb (by decide)))
      have h₁ : 32*b^3 ≤ b^1029 := (Nat.mul_le_mul_right _ hb).trans
        ((pow_succ' b 3).symm.le.trans (mono_exp hb (by decide)))
      omega

theorem fits_grid (hb : 32 ≤ b) : cols b ≤ 2^depth b := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right (b^1029) (show 2 ≤ b by omega)).trans
    ((pow_succ' b 1029).symm.le.trans (mono_exp hb (by decide)))

theorem small_rank (hb : 32 ≤ b) (hr : r ≤ 2^(b^3)) : 2+height r ≤ b^4 := by
  have h := Angle.cap_height hr
  have he : height r ≤ height (r+1) := height_mono (Nat.le_succ r)
  have hh := high hb 3 (by decide)
  have hw : 32*b^3 ≤ b^4 := (Nat.mul_le_mul_right _ hb).trans_eq (pow_succ' b 3).symm
  omega

theorem grid_price (hb : 32 ≤ b) (hr : r ≤ 2^(b^3)) :
    height r * (((2+height r)*(16*depth b)+4)+height r)+4 ≤ b^3250 := by
  have h := small_rank hb hr
  have hl : height r ≤ b^4 := by omega
  have ht : height r*((2+height r)*(16*depth b)) ≤ b^4*(b^4*(16*depth b)) :=
    Nat.mul_le_mul hl (Nat.mul_le_mul_right _ h)
  have h₂ := Nat.mul_le_mul hl hl
  have hp := high hb 3248 (by decide)
  have h₁ : 32*b^3248 ≤ b^3250 := (Nat.mul_le_mul_right _ hb).trans
    ((pow_succ' b 3248).symm.le.trans (mono_exp hb (by decide)))
  have h₃ := mono_exp hb (by decide : 4+4 ≤ 3248)
  have h₄ := mono_exp hb (by decide : 4 ≤ 3248)
  rw [show b^4*(b^4*(16*depth b))=16*b^3248 by unfold depth;ring] at ht
  rw [← pow_add] at h₂
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (height r) 4]
  omega

end LogRank.Tuned
