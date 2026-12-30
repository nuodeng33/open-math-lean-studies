module

public import LogRank.AsymSchedule

/-! The extra exponent in the depth cap is independent of the number of messages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Turns

theorem cost_upper (hk : 2 ≤ k) (hn : 1 ≤ n) (hr : height r ≤ n*n)
    (hw : 1140000*((height n+1)*n) ≤ height r/k+1) :
    Turns.price k r + 1 ≤ 2^(height r/k+1600200*n) := by
  have hp := schedule_price hk hn hr hw
  have ht : n ≤ (height n+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  have hk' : k ≤ height r := by
    by_contra! h
    rw [Nat.div_eq_of_lt h] at hw
    omega
  have hh : k ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    exact (hk'.trans hr).trans (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  have hx : 2^(1600000*n)+1 ≤ 2^(1600000*n+1) := by
    rw [pow_succ']
    have he : 1 ≤ 2^(1600000*n) := Nat.one_le_pow _ _ (by decide)
    omega
  have hs := hp.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hh)) hx)
  rw [← pow_add,← pow_add,← pow_add] at hs
  have hu : 0 < (2:ℕ)^(110+2*n+(height r/k+1)+(1600000*n+1)) := by positivity
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (by omega : 110+2*n+(height r/k+1)+(1600000*n+1)+1 ≤ height r/k+1600200*n))
  rw [pow_succ']
  omega

end LogRank.Asym
