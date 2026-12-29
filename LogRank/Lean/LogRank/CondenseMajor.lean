module

public import LogRank.CondenseRoot

/-! A typical paired word extends every successful protocol to one exact rectangle retaining at least fifteen sixteenths of each side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem typical (hd : (commMatrix f).rank ≤ d) (hw : w ∉ noise f m c d)
    (hc : Computes (sample f w) c) : Subtable.Major f c := by
  obtain ⟨p,hp,⟨hu,hv⟩,he⟩ := root hd hc
  have ht : 15*Fintype.card (X × Y) ≤ 16*(visible p w).card := by
    apply le_of_not_gt
    intro hx
    exact hw (mem_filter.mpr ⟨mem_univ _,visible p,mem_image_of_mem _ hp,
      fun i => mem_product.mpr ⟨hu i (mem_univ _),hv i (mem_univ _)⟩,hx⟩)
  let R := (p w (univ,univ)).1
  let C := (p w (univ,univ)).2
  rw [Fintype.card_prod] at ht
  change 15*(Fintype.card X*Fintype.card Y) ≤ 16*(R ×ˢ C).card at ht
  rw [card_product] at ht
  refine ⟨R,C,?_,?_,he⟩
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
    rw [mul_assoc,mul_assoc]
    exact ht.trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (card_le_univ _)))
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  rw [mul_left_comm (Fintype.card X) 15,mul_left_comm (Fintype.card X) 16]
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ _)))

theorem local_patch (hd : (commMatrix f).rank ≤ d) (h : Room m c d 0)
    (hc : ∀ w : Word X Y m, Computes (sample f w) c) : Subtable.Major f c := by
  obtain ⟨w,hw⟩ := Subtable.outside (rare f h)
  exact typical hd hw (hc w)

end LogRank.Condense
