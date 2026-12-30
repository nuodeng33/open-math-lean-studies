module

public import LogRank.JointAddressFamily

/-! Failure of the exact rectangle test and the corresponding protocol lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem Resists.mono (hf : Resists f k b) (hq : q ≤ b) : Resists f k q := by
  intro R S hR hS
  exact hf R S (hR.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)))
    (hS.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)))

theorem Resists.no_patch (hf : Resists f k b) : ¬ ProductRate.Patch f k b := by
  rintro ⟨R,S,hR,hS,I,J,_,_,P,Q,hp,hq,hr,hs,hl⟩
  let p : Policy ↥R ↥S k := ⟨I,J,P,Q,hp,hq,hr,hs⟩
  obtain ⟨i,j,hij⟩ := hf R S hR hS p (fun i j => Paths.signed (block f R S) i j) hl
  norm_num at hij

theorem depth [Nonempty X] [Nonempty Y] (hf : Resists f 1 b) :
    b ≤ detCommComplexity f := by
  by_contra! h
  have he := SlotMix.every (computes_min f) (Function.Embedding.refl X) (Function.Embedding.refl Y)
  exact (hf.mono h).no_patch he

theorem needed (hn : 8 ≤ n) (hh : 1 ≤ h) (hx : h ≤ n) :
    loss n h ≤ detCommComplexity (exampleTable n h) := by
  let _ : Nonempty (Fin (ParityGrid.letters h)) := ⟨⟨0,ParityGrid.letters_pos h⟩⟩
  exact depth (resist hn hh hx (Nat.one_le_pow _ _ (by decide)))

end LogRank.JointAddress
