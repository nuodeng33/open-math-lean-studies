module

public import LogRank.TurnsCore

/-! The two sides of a monochromatic rectangle may have very different sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

/-- Both dimensions are charged separately. The first set of inputs is the cheap side. -/
def Blocks (b B r : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
    (commMatrix f).rank ≤ r →
    ∃ (S : Finset X) (T : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^b*S.card ∧ Fintype.card Y ≤ 2^B*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, f x y = w

theorem Blocks.mono (h : Blocks b B r) (hb : b ≤ c) (hB : B ≤ C) (hs : s ≤ r) :
    Blocks c C s := by
  intro X Y _ _ _ _ f hf
  obtain ⟨S,T,w,hS,hT,he⟩ := h f (hf.trans hs)
  exact ⟨S,T,w,hS.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)),
    hT.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hB)),he⟩

end LogRank.Asym
