module

public import LogRank.EvenPanel

/-! Counts of row pairs constant on one or both coordinate projections. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset
open scoped Classical
variable {X Y : Type} {K : ℕ} {f : X → Y → Bool}

def Cap (f : X → Y → Bool) (K : ℕ) : Prop :=
  ∀ (U : Finset X) (V : Finset Y) (t : Bool),
    (∀ x ∈ U, ∀ y ∈ V, f x y = t) → U.card * V.card ≤ K

theorem Cap.swap (h : Cap f K) : Cap (Function.swap f) K := by
  intro V U t he
  rw [Nat.mul_comm]
  exact h U V t fun x hx y hy => he y hy x hx

variable [Fintype X]

def quiet (f : X → Y → Bool) (V : Finset Y) : Finset X :=
  univ.filter fun x => ∃ t, ∀ y ∈ V, f x y = t

def loose (f : X → Y → Bool) (V : Finset (Y × Y)) : Finset (X × X) :=
  (quiet f (V.image Prod.fst) ×ˢ univ) ∪ (univ ×ˢ quiet f (V.image Prod.snd))

def firm (f : X → Y → Bool) (V : Finset (Y × Y)) : Finset (X × X) :=
  quiet f (V.image Prod.fst) ×ˢ quiet f (V.image Prod.snd)

theorem quiet_le (h : Cap f K) (V : Finset Y) :
    (quiet f V).card * V.card ≤ 2 * K := by
  let U (b : Bool) := univ.filter fun x => ∀ y ∈ V, f x y = b
  have hs : quiet f V ⊆ U false ∪ U true := by
    intro x hx
    obtain ⟨t,ht⟩ := (mem_filter.mp hx).2
    cases t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have hc (b : Bool) : (U b).card * V.card ≤ K :=
    h (U b) V b fun _ hx => (mem_filter.mp hx).2
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add (hc false) (hc true)

omit [Fintype X] in
theorem pair_card (V : Finset (Y × Y)) :
    V.card ≤ (V.image Prod.fst).card * (V.image Prod.snd).card := by
  rw [← card_product]
  exact card_le_card fun _ h => mem_product.mpr
    ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩

theorem firm_le (h : Cap f K) (V : Finset (Y × Y)) :
    (firm f V).card * V.card ≤ 4*K^2 := by
  rw [firm,card_product]
  apply (Nat.mul_le_mul_left _ (pair_card V)).trans
  rw [mul_mul_mul_comm]
  exact (Nat.mul_le_mul (quiet_le h _) (quiet_le h _)).trans_eq (by ring)

theorem loose_le [Fintype Y] (h : Cap f K) (V : Finset (Y × Y)) :
    (loose f V).card * V.card ≤ 4*K*(Fintype.card X * Fintype.card Y) := by
  apply (Nat.mul_le_mul (card_union_le _ _) (pair_card V)).trans
  rw [card_product,card_product,card_univ,Nat.add_mul]
  have hp (T : Finset Y) : Fintype.card X * T.card ≤ Fintype.card X * Fintype.card Y :=
    Nat.mul_le_mul_left _ (card_le_univ _)
  rw [mul_mul_mul_comm (quiet f _).card,mul_mul_mul_comm (Fintype.card X)]
  exact (Nat.add_le_add (Nat.mul_le_mul (quiet_le h _) (hp _))
    (Nat.mul_le_mul (hp _) (quiet_le h _))).trans_eq (by ring)

end LogRank.ChoiceTree
