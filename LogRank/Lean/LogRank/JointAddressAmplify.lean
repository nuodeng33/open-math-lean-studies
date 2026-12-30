module

public import LogRank.JointAddressRestriction
public import LogRank.JointAddressMenu

/-! Amplify any table by independent selectors and a common Walsh address. Both rank bounds concern the ordinary Boolean matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open JointSelect

abbrev Side (X : Type) (n : ℕ) := RelayCost.Input X (66*n) (132*n)

def amplify (f : X → Y → Bool) (n : ℕ) : Side X n → Side Y n → Bool :=
  RelayCost.table f (66*n) (132*n) (index _)

variable {f : X → Y → Bool}

theorem size [Fintype X] [Fintype Y] (hn : 1 ≤ n) (f : X → Y → Bool) :
    (commMatrix f).rank^(66*n) ≤ (commMatrix (amplify f n)).rank ∧
    (commMatrix (amplify f n)).rank ≤ (8*((commMatrix f).rank+1))^(66*n) ∧
    detCommComplexity (amplify f n) ≤ 66*n * detCommComplexity f + 132*n + 1 := by
  refine ⟨RelayCost.rank_power f _ (by omega : 0 < 132*n) _,
    (RelayCost.rank_le f (66*n) (132*n) (index _)).trans_eq ?_,
    RelayCost.comm_le f _ _ _⟩
  rw [mul_pow,show 8 = (2:ℕ)^3 by decide,← pow_mul,show 66*n+132*n = 3*(66*n) by omega]

theorem fit (hn : 8 ≤ n) (hb : b+1 ≤ n*ℓ) (hl : ℓ ≤ 2^n) (hk : k ≤ 2^(4*n)) :
    2^18*(k+(b+1)+height (2^(66*n)*(132*n)+1)+1) ≤ 2^(8*n) := by
  have hm : ℓ ≤ ParityGrid.side n :=
    (hl.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have ha := (hb.trans (Nat.mul_le_mul_left _ hm)).trans_eq
    (loss_succ (by omega : 1 ≤ n) n).symm
  exact le_trans (Nat.mul_le_mul_left _ (by omega :
    k+(b+1)+height (2^(66*n)*(132*n)+1)+1 ≤
      k+(loss n n+1)+height (2^(66*n)*(132*n)+1)+1)) (allowed hn (by omega) le_rfl hk)

end LogRank.JointAddress
