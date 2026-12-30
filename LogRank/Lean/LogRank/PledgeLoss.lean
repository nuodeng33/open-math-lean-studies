module

public import LogRank.PledgeAgrees

/-! One exceptional set works even when the labels are selected
separately at each actual column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

variable [Fintype Y]

def bad (D : Finset (Finset Y)) (C : I → Y → Bool) :=
  univ.filter fun y => ¬GoodAt D C y

variable [Fintype I]

theorem mass (hr : 2 ≤ r) (hi : Fintype.card I ≤ r^m)
    (C : I → Y → Bool) :
    r^3*(bad (regions C r m) C).card ≤ Fintype.card Y := by
  let s := r^(2*m+5)
  let E (z : Test I) := if s*(joint C z).card < Fintype.card Y then joint C z else ∅
  have h (z : Test I) : s*(E z).card ≤ Fintype.card Y := by
    unfold E
    split
    · omega
    simp
  have hu : bad (regions C r m) C ⊆ univ.biUnion E := by
    intro y hy
    by_contra hn
    apply (mem_filter.mp hy).2
    intro b c
    let z : Test I := ((b,c),(C b y,C c y))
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
  exact ht.trans (Nat.mul_le_mul_right _ (Oracle.tests hr hi))

end LogRank.Pledge
