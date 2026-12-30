module

public import LogRank.ChoiceLocalRobust

/-! Two lists leave a simultaneous good pair if each excludes strictly less than half the other set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

theorem crossed {U : Finset X} {V : Finset Y} (hu : U.Nonempty) (hv : V.Nonempty)
    (A : X → Finset Y) (B : Y → Finset X)
    (ha : ∀ x ∈ U, 2*(A x).card < V.card)
    (hb : ∀ y ∈ V, 2*(B y).card < U.card) :
    ∃ x ∈ U, ∃ y ∈ V, y ∉ A x ∧ x ∉ B y := by
  let L (x : X) := (A x).image (fun y => (x,y))
  let R (y : Y) := (B y).image (fun x => (x,y))
  have hl := card_biUnion_le_card_mul U L ((V.card-1)/2)
    (fun x hx => card_image_le.trans (by have := ha x hx; omega))
  have hr := card_biUnion_le_card_mul V R ((U.card-1)/2)
    (fun y hy => card_image_le.trans (by have := hb y hy; omega))
  have ht : U.card*((V.card-1)/2)+V.card*((U.card-1)/2) < U.card*V.card := by
    have h₁ := Nat.mul_lt_mul_of_pos_left
      (show 2*((V.card-1)/2) < V.card by have := hv.card_pos; omega) hu.card_pos
    have h₂ := Nat.mul_lt_mul_of_pos_left
      (show 2*((U.card-1)/2) < U.card by have := hu.card_pos; omega) hv.card_pos
    nlinarith only [h₁,h₂]
  by_contra! h
  have hc : U ×ˢ V ⊆ U.biUnion L ∪ V.biUnion R := by
    rintro ⟨x,y⟩ hh
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    by_cases ha' : y ∈ A x
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ ha'⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ (h x hx y hy ha')⟩)
  have hf := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add hl hr))
  rw [card_product] at hf
  exact ht.not_ge hf

end LogRank.ChoiceLocal
