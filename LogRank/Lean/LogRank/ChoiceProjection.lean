module

public import LogRank.ChoiceProjectionFiber

/-! Pass from large projections in each retained fiber to five fixed branches
that each work at many base points. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset
open scoped Classical
variable {X A J : Type} {b c : ℕ}

private theorem frequent [Fintype J] [Nonempty J] (S : Finset J) (F : Branch → Finset J)
    (hs : Fintype.card J ≤ 2^(b+1) * S.card)
    (hf : ∀ x ∈ S, 5 ≤ (univ.filter fun i => x ∈ F i).card) :
    5 ≤ (univ.filter fun i => Fintype.card J ≤ 2^(b+5) * (F i).card).card := by
  let B := univ.filter fun i => Fintype.card J ≤ 2^(b+5) * (F i).card
  change 5 ≤ B.card
  by_contra! hb
  have hu : S ⊆ Bᶜ.biUnion F := by
    intro x hx
    by_contra h
    have ht : (univ.filter fun i => x ∈ F i) ⊆ B := by
      intro i hi
      by_contra hn
      exact h (mem_biUnion.mpr ⟨i,mem_compl.mpr hn,(mem_filter.mp hi).2⟩)
    exact hb.not_ge ((hf x hx).trans (card_le_card ht))
  have hk (i : Branch) (hi : i ∈ Bᶜ) : 2^(b+5) * (F i).card ≤ Fintype.card J :=
    (lt_of_not_ge fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)).le
  have he : 2^(b+5) * S.card ≤ 8 * Fintype.card J := by
    apply (Nat.mul_le_mul_left _ ((card_le_card hu).trans card_biUnion_le)).trans
    rw [Finset.mul_sum]
    apply (sum_le_sum hk).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ Bᶜ).trans_eq (by simp [Branch]))
  have ht := Nat.mul_le_mul_left 16 hs
  rw [show 2^(b+5) = 16 * 2^(b+1) from by
    rw [show b+5 = 4+(b+1) by omega, pow_add]; rfl, Nat.mul_assoc] at he
  have hp : 0 < Fintype.card J := Fintype.card_pos
  omega

theorem many [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]
    {R : Finset (Input X A)} (hb : b+1 ≤ 4*c)
    (hr : Fintype.card (Input X A) ≤ 2^b * R.card) :
    5 ≤ (univ.filter (fun i : Branch => Fintype.card (Fin 3 → X) ≤
      2^(b+5) * (univ.filter (fun x => Fintype.card A ≤ 2^c * (proj R x i).card)).card)).card := by
  apply frequent (JointAddress.large R (b+1))
    (fun i => univ.filter fun x => Fintype.card A ≤ 2^c * (proj R x i).card)
    (JointAddress.retain hr)
  intro x hx
  simp only [mem_filter,mem_univ,true_and]
  exact fiber_large hb (mem_filter.mp hx).2

end LogRank.ChoiceTree
