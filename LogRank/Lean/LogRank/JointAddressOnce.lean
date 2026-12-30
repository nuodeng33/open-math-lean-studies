module

public import LogRank.JointAddressMeasure

/-! A single additive loss controls the original depth. The retained rectangle may be picked separately in either model. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

/-- At a length linear in the rank bit length, the first successful
test need only be charged once. The two tests allow exponential budgets. -/
theorem once [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      let H := height r
      let n := 2*H+8
      (commMatrix (amplify g n)).rank ≤ 2^((3+H)*(66*n)) ∧
      detCommComplexity f ≤ (H+1)*(H+138)+3+start g n ∧
      start g n ≤ finish g n ∧ finish g n ≤ 66*n*(detCommComplexity f+1) := by
  obtain ⟨I,J,_,_,_,_,l,e,h⟩ := measure hr
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,?_⟩
  intro g H n
  obtain ⟨h₁,h₂,h₃⟩ := h n (by unfold n; omega) (by unfold n H; omega)
  refine ⟨h₁.trans ?_,h₂.trans (cost_short (by unfold n H; omega) _),h₃⟩
  have hau : 8*(r+1) ≤ 2^(3+H) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 8 (lt_two_height r)
  exact (Nat.pow_le_pow_left hau _).trans_eq (pow_mul 2 (3+H) (66*n)).symm

theorem example_gap (hn : 8 ≤ n) (hh : 1 ≤ h) (hx : h ≤ n) :
    Gap (ParityGrid.table h) n (loss n h) := by
  let _ : Nonempty (Fin (ParityGrid.letters h)) := ⟨⟨0,ParityGrid.letters_pos h⟩⟩
  exact gap_of_avoids (of_moment (side_lower hh)
    (ParityGrid.side_even h) (ParityGrid.price_upper h))
    hn (loss_succ (by omega) h).le (allowed hn hh hx le_rfl)

end LogRank.JointAddress
