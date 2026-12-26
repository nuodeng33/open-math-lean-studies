import SixPhysicalRecovery
import Mathlib.Tactic
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- The exact translated even/odd slot basis: slot 2i is Z^i,
slot 2i+1 is U*Z^i. -/
def slotBasis (Z U : P) (k : ℕ) : P := Z^(k/2) * (if k%2=0 then 1 else U)
def decodeSlots {n : ℕ} (Z U : P) (a : Fin n → ℝ) : P :=
  ∑ k, a k • slotBasis Z U k.val

theorem slot0_mem (Z U : P) : slotBasis Z U 0∈freeSpan Z U := by
  simpa [slotBasis] using free1 Z U

theorem slot1_mem (Z U : P) : slotBasis Z U 1∈freeSpan Z U := by
  simpa [slotBasis] using freeU Z U

theorem slot2_mem (Z U : P) : slotBasis Z U 2∈freeSpan Z U := by
  simpa [slotBasis] using freeZ Z U

theorem slot4_mem (Z U : P) : slotBasis Z U 4∈freeSpan Z U := by
  simpa [slotBasis] using freeZ2 Z U

def freeSlot (k : ℕ) : Prop := k=0 ∨ k=1 ∨ k=2 ∨ k=4

theorem freeSlot_mem (Z U : P) (k : ℕ) (hk : freeSlot k) :
    slotBasis Z U k∈freeSpan Z U := by
  rcases hk with rfl|rfl|rfl|rfl
  · exact slot0_mem Z U
  · exact slot1_mem Z U
  · exact slot2_mem Z U
  · exact slot4_mem Z U

theorem decodeSlots_free {n : ℕ} (Z U : P) (a : Fin n→ℝ)
    (ha : ∀ k, ¬freeSlot k.val → a k=0) :
    decodeSlots Z U a∈freeSpan Z U := by
  apply Submodule.sum_mem
  intro k _
  by_cases hk : freeSlot k.val
  · exact Submodule.smul_mem _ _ (freeSlot_mem Z U _ hk)
  · rw [ha k hk, zero_smul]
    exact Submodule.zero_mem _

theorem decodeSlots_add {n : ℕ} (Z U : P) (a b : Fin n→ℝ) :
    decodeSlots Z U (a+b) = decodeSlots Z U a + decodeSlots Z U b := by
  unfold decodeSlots
  simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem decodeSlots_sub {n : ℕ} (Z U : P) (a b : Fin n→ℝ) :
    decodeSlots Z U (a-b) = decodeSlots Z U a - decodeSlots Z U b := by
  unfold decodeSlots
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem decodeSlots_smul {n : ℕ} (Z U : P) (a : Fin n→ℝ) (c : ℝ) :
    decodeSlots Z U (c•a) = c•decodeSlots Z U a := by
  unfold decodeSlots
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

/-- Once the genuine pivot recurrence has discharged the non-residual
coefficients, the remaining residual equations suffice exactly; every free
coefficient remains arbitrary. -/
theorem residualSpan_of_slots {n : ℕ} (Z U H T0 : P)
    (a h t : Fin n→ℝ) (c d : ℝ)
    (hh : decodeSlots Z U h=H) (ht : decodeSlots Z U t=T0)
    (heq : ∀ k, ¬freeSlot k.val → a k=c*t k+d*h k) :
    decodeSlots Z U a∈extend (extend (freeSpan Z U) H) T0 := by
  let e := a-c•t-d•h
  have he : decodeSlots Z U e ∈ freeSpan Z U := by
    apply decodeSlots_free
    intro k hk
    dsimp [e]
    rw [heq k hk]
    ring
  have hi : decodeSlots Z U e = decodeSlots Z U a-c•T0-d•H := by
    simp only [e,decodeSlots_sub,decodeSlots_smul,hh,ht]
  let V := extend (extend (freeSpan Z U) H) T0
  have h1 : decodeSlots Z U e∈V := extend_old (extend_old he)
  have h2 : c•T0∈V := Submodule.smul_mem _ _ (extend_new _ _)
  have h3 : d•H∈V := Submodule.smul_mem _ _ (extend_old (extend_new _ _))
  have h4 := V.add_mem (V.add_mem h1 h3) h2
  rw [hi] at h4
  simpa only [sub_add_cancel,sub_add_cancel_right] using h4

#print axioms decodeSlots_free
#print axioms residualSpan_of_slots
end
end ChapterSixVolume
