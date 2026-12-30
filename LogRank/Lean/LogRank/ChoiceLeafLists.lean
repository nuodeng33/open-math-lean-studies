module

public import LogRank.JointAddressFamily
public import Mathlib.Algebra.Group.Fin.Basic

/-! For either fixed summand each listed sum removes at most one pair.
The retained sets have more than twice as many elements as either list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree
open Finset JointAddress
open scoped Classical

variable {s k : ℕ}

private theorem leaf_room (hs : 64 ≤ s) : 3*s+8 ≤ 2^(s-32) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [show s+1-32 = (s-32)+1 by omega,pow_succ]
    omega

theorem leaf_lists_short (hs : 64 ≤ s) (hk : k ≤ 2^(s-32))
    {U : Finset (Fin (2^s))} (hu : Fintype.card (Fin (2^s)) ≤ 2^5 * U.card) :
    2 * (2^18*(k+5+height (2^s*(2*s)+1)+1)) < U.card := by
  have hb := bits s (2*s)
  have hr := leaf_room hs
  have he : 2^s = 2^(s-32)*2^32 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [Fintype.card_fin] at hu
  omega

theorem leaf_escape {D : Type} (z : D ≃ Fin (2^s))
    {U V : Finset (Fin (2^s))} (hu : 2*k < U.card) (hv : 2*k < V.card)
    {A B : Fin (2^s) → Finset D}
    (ha : ∀ x ∈ U, (A x).card ≤ k) (hb : ∀ y ∈ V, (B y).card ≤ k) :
    ∃ x ∈ U, ∃ y ∈ V, z.symm (x+y) ∉ A x ∧ z.symm (x+y) ∉ B y := by
  let L (x : Fin (2^s)) := (A x).image fun w => (x,z w - x)
  let R (y : Fin (2^s)) := (B y).image fun w => (z w - y,y)
  have hl := card_biUnion_le_card_mul U L k (fun x hx => card_image_le.trans (ha x hx))
  have hr := card_biUnion_le_card_mul V R k (fun y hy => card_image_le.trans (hb y hy))
  have ht : U.card*k + V.card*k < U.card*V.card := by
    have h₁ := Nat.mul_lt_mul_of_pos_left hv (by omega : 0 < U.card)
    have h₂ := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < V.card)
    nlinarith only [h₁,h₂]
  by_contra! h
  have hc : U ×ˢ V ⊆ U.biUnion L ∪ V.biUnion R := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    by_cases h₀ : z.symm (x+y) ∈ A x
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨x,hx,mem_image.mpr ⟨_,h₀,by simp⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨y,hy,mem_image.mpr ⟨_,h x hx y hy h₀,by simp⟩⟩)
  have hh := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add hl hr))
  rw [card_product] at hh
  exact ht.not_ge hh

end LogRank.ChoiceTree
