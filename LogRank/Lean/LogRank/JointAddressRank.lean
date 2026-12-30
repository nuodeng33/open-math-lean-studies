module

public import LogRank.JointAddressPatch
public import LogRank.RelayCostFloor
public import LogRank.RelayCostRank

/-! The actual 0/1 rank grows at the scale of the independent selector bits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

def ranks (n h : ℕ) := (commMatrix (exampleTable n h)).rank

theorem rank_min (hn : 1 ≤ n) (h : ℕ) :
    2^(66*n*h*2^h) ≤ ranks n h := by
  have h₀ : 2^(h*2^h) ≤ (commMatrix (ParityGrid.table h)).rank := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (ParityGrid.letters_floor h) _).trans
      (ParityGrid.tensor_floor h _ (ParityGrid.letters_pos h))
  apply le_trans _ (RelayCost.rank_power (ParityGrid.table h) (66*n)
    (by omega : 0 < 132*n) (index _))
  rw [show 66*n*h*2^h = h*2^h*(66*n) by ring,pow_mul]
  exact Nat.pow_le_pow_left h₀ _

theorem rank_max (n : ℕ) (hh : 1 ≤ h) :
    ranks n h ≤ 2^(198*n+40*h*2^h*(66*n)) := by
  have he : height (commMatrix (ParityGrid.table h)).rank ≤ 40*h*2^h :=
    (height_mono (le_max_left _ _)).trans (ParityGrid.actual_upper hh)
  have hu : (commMatrix (ParityGrid.table h)).rank + 1 ≤ 2^(40*h*2^h) :=
    (lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) he)
  apply (RelayCost.rank_le (ParityGrid.table h) (66*n) (132*n) (index _)).trans
  rw [show 198*n = 66*n+132*n by omega,pow_add _ (66*n+132*n),pow_mul _ _ (66*n)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)

theorem lengths (hn : 1 ≤ n) (hh : 1 ≤ h) :
    66*n*h*2^h+1 ≤ height (ranks n h) ∧ height (ranks n h) ≤ 3000*n*h*2^h := by
  have hl := height_mono (rank_min hn h)
  have hu := height_mono (rank_max n hh)
  unfold height at hl hu
  rw [Nat.log_pow (by decide : 1 < 2)] at hl hu
  refine ⟨hl,hu.trans ?_⟩
  have hi : n ≤ n*h*2^h := (Nat.le_mul_of_pos_right _ hh).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith only [hi,hn]

end LogRank.JointAddress
