module

public import LogRank.JointAddressInterval

/-! An unconditional comparison between the communication of the input and the onset of a local half-error response after amplification. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

/-- The restriction is fixed even before the repetition length is known.
The right-hand estimate contains no additive charge for the mask budget. -/
theorem measure (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      ∀ n : ℕ, 8 ≤ n → height r ≤ n →
      (commMatrix (amplify g n)).rank ≤ (8*(r+1))^(66*n) ∧
      detCommComplexity f ≤ cost r (start g n/n) ∧
      start g n ≤ finish g n ∧ finish g n ≤ 66*n*(detCommComplexity f+1) := by
  obtain ⟨I,J,_,_,_,_,l,e,h⟩ := amplification hr
  let g := fun i j => f (l i) (e j)
  have hg : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  have hd : detCommComplexity g ≤ detCommComplexity f := ((computes_min f).pullInputs l e).cost_le
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,?_⟩
  intro g' n hn hl
  obtain ⟨hr',_,hh⟩ := h n hn hl
  obtain ⟨_,ha,hb,_⟩ := interval hn ((height_mono hg).trans hl)
  have he := (mono_le (short g)).trans (Nat.succ_le_succ hd)
  refine ⟨hr',?_,ha,hb.trans (Nat.mul_le_mul_left _ he)⟩
  refine (hh (start g n)).resolve_right ?_
  intro ht
  exact (start_spec hn g).elim ht.1.no_fall (fun hr => hr (ht.2 _ le_rfl).1)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem cost_short (hn : 2*(height r+1) ≤ n) (b : ℕ) :
    cost r (b/n) ≤ (height r+1)*(height r+138)+3+b := by
  have he := (Nat.mul_le_mul_right (b/n) hn).trans (Nat.mul_div_le b n)
  rw [cost]
  nlinarith only [he]

end LogRank.JointAddress
