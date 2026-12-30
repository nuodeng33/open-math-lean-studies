module

public import LogRank.JointAddressThresholds
public import LogRank.JointReturn

/-! For every finite table compare the loss of its first monochromatic rectangle to the two prices on the amplified table. -/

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

theorem common (hn : 8 ≤ n) (f : X → Y → Bool) : clears f n (66*n*mono f) :=
  return_menu hn (mono_spec f)

theorem finish_spec (hn : 8 ≤ n) (f : X → Y → Bool) : clears f n (finish f n) :=
  Nat.sInf_mem (s := {b : ℕ | clears f n b}) ⟨_,common hn f⟩

theorem start_spec (hn : 8 ≤ n) (f : X → Y → Bool) :
    falls f n (start f n) ∨ ¬ Resists (amplify f n) (2^(4*n)) (start f n) := by
  apply Nat.sInf_mem (s := {b : ℕ | falls f n b ∨ ¬ Resists (amplify f n) (2^(4*n)) b})
  obtain ⟨R,S,hR,hS,hw,_⟩ := finish_spec hn f
  exact ⟨finish f n,Or.inl ⟨R,S,hR,hS,hw.trans_le (by norm_num)⟩⟩

theorem interval [Nonempty X] [Nonempty Y] (hn : 8 ≤ n)
    (hl : height (commMatrix f).rank ≤ n) :
    mono f ≤ 2*(start f n/n)+134 ∧
    start f n ≤ finish f n ∧ finish f n ≤ 66*n*mono f ∧
    clears f n (finish f n) := by
  have hc := finish_spec hn f
  exact ⟨obstruction hn hl (start_spec hn f),compare hc,
    Nat.sInf_le (s := {b : ℕ | clears f n b}) (common hn f),hc⟩

end LogRank.JointAddress
