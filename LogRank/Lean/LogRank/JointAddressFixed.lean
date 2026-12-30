module

public import LogRank.JointAddressResistance

/-! Fix one restriction before the amplification length, the loss and the entire strategy class are chosen. -/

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

def cost (r q : ℕ) := (height r+1)*(2*(q+64)+10+height r)+3

theorem over (r q : ℕ) : q+64 ≤ cost r q := by
  unfold cost
  have h := Nat.le_mul_of_pos_left (2*(q+64)+10+height r) (by omega : 0 < height r+1)
  omega

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

omit [Nonempty X] [Nonempty Y] in
theorem smaller (hf : Mixed f k) (hb : b ≤ k) : Mixed f b := by
  intro U V hu hv
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  exact hf U V (hu.trans (Nat.mul_le_mul_right _ h)) (hv.trans (Nat.mul_le_mul_right _ h))

theorem fixed (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), ∀ q : ℕ, cost r q < detCommComplexity f →
        Mixed (fun i j => f (l i) (e j)) (2*(q+64)+6) := by
  have hx : ∃ q, detCommComplexity f ≤ cost r q :=
    ⟨_,(Nat.le_add_right (detCommComplexity f) 64).trans (over _ _)⟩
  by_cases h₀ : Nat.find hx = 0
  · refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,
      Function.Embedding.refl _,Function.Embedding.refl _,?_⟩
    intro q h
    have h₁ := Nat.find_spec hx
    rw [h₀] at h₁
    exact False.elim (h.not_ge (h₁.trans (by unfold cost; gcongr; omega)))
  let d := Nat.find hx - 1
  have h₁ : cost r d < detCommComplexity f :=
    lt_of_not_ge (Nat.find_min hx (show d < Nat.find hx by unfold d; omega))
  have hd : (height r+1)*(2*(d+64)+6+4+height r)+3 < detCommComplexity f := by
    rw [add_assoc (2*(d+64)) 6 4]
    exact h₁
  obtain ⟨I,J,_,_,_,_,l,e,hg⟩ := restriction hr hd
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,?_⟩
  intro q h
  have hh : q < Nat.find hx := by
    by_contra! hs
    have hc : cost r (Nat.find hx) ≤ cost r q := by unfold cost; gcongr; exact hs
    exact h.not_ge ((Nat.find_spec hx).trans hc)
  exact smaller hg (by unfold d; omega)

end LogRank.JointAddress
