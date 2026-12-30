module

public import LogRank.JointAddressRank
public import LogRank.RelayCostProtocol

/-! An explicit protocol matches the obstructed loss up to a constant and costs at most the square of the rank bit length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

theorem loss_floor (hn : 1 ≤ n) (h : ℕ) : n*h*3^h ≤ loss n h := by
  have hu := loss_succ hn h
  rw [ParityGrid.side] at hu
  have hp : 0 < n*3^h := by positivity
  nlinarith only [hu,hp,show 0 ≤ n*h*3^h from Nat.zero_le _]

theorem send (hn : 1 ≤ n) (hh : 1 ≤ h) :
    detCommComplexity (exampleTable n h)+1 ≤ 2600*n*h*3^h := by
  have hx := RelayCost.comm_le (ParityGrid.table h) (66*n) (132*n) (index _)
  have he := Nat.mul_le_mul_left (66*n) (ParityGrid.upper_protocol hh)
  have hp : n ≤ n*h*3^h := (Nat.le_mul_of_pos_right _ hh).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  unfold exampleTable
  nlinarith only [hx,he,hp,hn]

theorem scale (hn : 8 ≤ n) (hh : 1 ≤ h) (hx : h ≤ n) :
    loss n h ≤ detCommComplexity (exampleTable n h) ∧
    detCommComplexity (exampleTable n h)+1 ≤ 1300*(loss n h+1) := by
  refine ⟨needed hn hh hx,(send (by omega : 1 ≤ n) hh).trans ?_⟩
  rw [loss_succ (by omega),ParityGrid.side]
  nlinarith only [Nat.zero_le (n*3^h)]

theorem square (hn : 1 ≤ n) (hh : 1 ≤ h) :
    detCommComplexity (exampleTable n h)+1 ≤ height (ranks n h)^2 := by
  have hu : 3^h ≤ (2^h)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hl : 66*n*h*2^h ≤ height (ranks n h) :=
    (Nat.le_succ _).trans (lengths hn hh).1
  apply (send hn hh).trans
  apply le_trans _ (Nat.pow_le_pow_left hl 2)
  rw [mul_pow (66*n*h)]
  refine Nat.mul_le_mul ?_ hu
  have he := Nat.le_self_pow (by decide : 2 ≠ 0) (n*h)
  nlinarith only [he,Nat.zero_le (n*h)]

end LogRank.JointAddress
