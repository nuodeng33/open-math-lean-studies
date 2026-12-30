module

public import LogRank.BraidGap

/-! Two simultaneous strict inequalities from one score space
make a common subset after paying for only two one-sided errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

open LogRank.Bracket
variable [Fintype Y]

theorem retain (h : Fintype.card Y ≤ 4*s*(region v ∩ region w).card)
    (h₁ : 2*(8*s)*(region v \ A).card < Fintype.card Y)
    (h₂ : 2*(8*s)*(region w \ B).card < Fintype.card Y) :
    Fintype.card Y ≤ 8*s*(A ∩ B).card := by
  have he : region v ∩ region w ⊆ (A ∩ B) ∪ ((region v \ A) ∪ (region w \ B)) := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    tauto
  have ht := Nat.mul_le_mul_left s ((card_le_card he).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _)))
  simp only [mul_add,mul_assoc] at h h₁ h₂ ht ⊢
  omega

def pairs (D : Finset (Finset Y)) (s : ℕ) :=
  ((D ×ˢ D).image fun p => p.1 ∩ p.2).filter fun A => Fintype.card Y ≤ s*A.card

theorem inside_pair {D : Finset (Finset Y)}
    (hi : ∀ v ∈ W, ∃ A ∈ D, A ⊆ region v ∧
      2*(8*s)*(region v \ A).card < Fintype.card Y)
    (hv : v ∈ W) (hw : w ∈ W) (hh : Fintype.card Y ≤ 4*s*(region v ∩ region w).card) :
    ∃ A ∈ pairs D (8*s), A ⊆ region v ∩ region w := by
  obtain ⟨A,hA,ha,h₁⟩ := hi v hv
  obtain ⟨B,hB,hb,h₂⟩ := hi w hw
  exact ⟨A ∩ B,mem_filter.mpr ⟨mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩,
    retain hh h₁ h₂⟩,inter_subset_inter ha hb⟩

end LogRank.Braid
