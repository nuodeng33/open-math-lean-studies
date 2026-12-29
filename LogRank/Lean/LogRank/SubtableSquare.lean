module

public import LogRank.SubtableCopy

/-! For a fixed rank and cost, it suffices to save a logarithmic number of bits at one input length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def overhead (r c : ℕ) := height r + height (c+height r+1) + 9

def length (r c : ℕ) := c + overhead r c

theorem fits (r c : ℕ) : width r c + r ≤ 2^length r c := by
  have hr : r+1 ≤ 2^height r := lt_two_height _
  have ha : c+height r+1 ≤ 2^height (c+height r+1) := (lt_two_height _).le
  have he : width r c ≤ 2^(c+height r+height (c+height r+1)+8) := by
    unfold width
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hr) ha)).trans_eq ?_
    rw [show 256 = (2:ℕ)^8 by decide,← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  have ht : height r ≤ c+height r+height (c+height r+1)+8 := by omega
  have hx := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  rw [show length r c = (c+height r+height (c+height r+1)+8)+1 by unfold length overhead;omega,
    pow_succ]
  omega

def Saves (r c : ℕ) :=
  ∀ g : Fin (2^length r c) → Fin (2^length r c) → Bool, (commMatrix g).rank = r →
    detCommComplexity g + overhead r c ≤ length r c

theorem transfer [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hs : Saves (commMatrix f).rank c) :
    detCommComplexity f ≤ c + 2*min c (Nat.log 2 (commMatrix f).rank) := by
  by_contra! h
  have hw := (hard (f := f) le_rfl h).witness
  obtain ⟨g,hg,hh⟩ := (hw.weaken (fits _ _) le_rfl).square
  have ht := hs g hg
  exact hh.not_ge (Nat.le_of_add_le_add_right
    (show detCommComplexity g + overhead (commMatrix f).rank c ≤ c + overhead (commMatrix f).rank c from ht))

end LogRank.Subtable
