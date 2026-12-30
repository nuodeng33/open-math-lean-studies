module

public import LogRank.AsymSchedule
public import LogRank.AsymCeil

/-! At every message count the long loss can be absorbed in the block name. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Turns

def extra (k r : ℕ) := root r + 1140000*k*(height (height r)+1)

theorem slack (hk : 1 ≤ k) (r : ℕ) :
    Blocks (2^(3500000*extra k r)) (2^(height r/k+3420000*extra k r)) r := by
  have hx := root_square r
  have ha : root r ≤ extra k r := Nat.le_add_right _ _
  obtain ⟨n,m,hn,hna,hm,hma,ha',hs,hr,hq⟩ :=
    divide (height_pos r) hk (hx.trans (Nat.mul_le_mul ha ha)) (Nat.le_add_left _ _)
  have hh := (lt_two_height r).trans_le (Nat.pow_le_pow_right (by decide) hr)
  intro X Y _ _ _ _ f hf
  obtain ⟨S,T,w,hS,hT,he⟩ := sizes hn hna hm ha' hs hh f hf
  refine ⟨S,T,w,?_,?_,he⟩
  · exact hS.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))))
  exact hT.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) hq)))

theorem list (hk : 2 ≤ k) (r : ℕ) :
    Universal (schedule (k-2) (2*2^(height r/k+1)*(2^(3500000*extra k r)+1))) r := by
  have ha : root r ≤ extra k r := Nat.le_add_right _ _
  apply Blocks.play (slack (by omega : 1 ≤ k) r) hk (by positivity) _ (bin_power (by omega) _) _
  · rw [mul_assoc]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_succ _))
  exact (height_budget (root_square r)).trans (Nat.pow_le_pow_right (by decide) (by omega))

end LogRank.Asym
