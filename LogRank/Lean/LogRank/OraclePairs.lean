module

public import LogRank.OracleDecision

/-! The label set is arbitrary and chosen before the basis. For
most columns every pair of its observed values has a large witness set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

variable [Fintype I] [Fintype Y]

abbrev Test (I : Type) := (I × I) × (Bool × Bool)

def joint (C : I → Y → Bool) (z : Test I) :=
  univ.filter fun y => C z.1.1 y = z.2.1 ∧ C z.1.2 y = z.2.2

def regions (C : I → Y → Bool) (r m : ℕ) :=
  (univ.image (joint C)).filter fun A => Fintype.card Y ≤ r^(2*m+5)*A.card

omit [Fintype I] [Fintype Y] in
theorem tests [Fintype J] (hr : 2 ≤ r) (hi : Fintype.card J ≤ r^m) :
    Fintype.card (Test J) ≤ r^(2*m+2) := by
  simp only [Test,Fintype.card_prod,Fintype.card_bool]
  rw [pow_add,two_mul m,pow_add,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul hi hi) (Nat.mul_le_mul hr hr)

theorem few (hr : 2 ≤ r) (hi : Fintype.card I ≤ r^m) (C : I → Y → Bool) :
    (regions C r m).card ≤ r^(2*m+2) := by
  apply ((card_filter_le ..).trans card_image_le).trans
  rw [card_univ]
  exact tests hr hi

theorem covers (hr : 2 ≤ r) (hi : Fintype.card I ≤ r^m)
    (P : (Fin r → Bool) → I) (C : I → Y → Bool) :
    r^3*(omitted (regions C r m) P C).card ≤ Fintype.card Y := by
  let s := r^(2*m+5)
  let E (z : Test I) := if s*(joint C z).card < Fintype.card Y then joint C z else ∅
  have h (z : Test I) : s*(E z).card ≤ Fintype.card Y := by
    unfold E
    split
    · omega
    simp
  have hu : omitted (regions C r m) P C ⊆ univ.biUnion E := by
    intro y hy
    by_contra hn
    apply (mem_filter.mp hy).2
    intro b c
    let z : Test I := ((P b,P c),(C (P b) y,C (P c) y))
    have he : Fintype.card Y ≤ s*(joint C z).card := by
      by_contra! hz
      apply hn
      apply mem_biUnion.mpr
      exact ⟨z,mem_univ _,by simp only [E,ite_eq_left hz]; exact mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem (joint C) (mem_univ z),he⟩,fun j hj =>
      (mem_filter.mp hj).2⟩
  have he := Nat.mul_le_mul_left s ((card_le_card hu).trans card_biUnion_le)
  rw [mul_sum] at he
  have ht := he.trans (sum_le_sum (s:=univ) fun i _ => h i)
  rw [sum_const,card_univ,smul_eq_mul] at ht
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < r^(2*m+2))
  rw [← mul_assoc,← pow_add,show 2*m+2+3 = 2*m+5 by omega]
  exact ht.trans (Nat.mul_le_mul_right _ (tests hr hi))

end LogRank.Oracle
