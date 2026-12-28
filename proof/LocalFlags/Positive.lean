module

public import LocalFlags.Selection

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset

def positive (D : Finset ℕ) (m : ℕ) := D.filter fun i => 0 < i ∧ i ≤ m

variable {D : Finset ℕ} {m p q : ℕ}

lemma intersect_size {A B R : Finset ℕ} (sub : A ⊆ B) (small : R ⊆ B)
    (enough : B.card ≤ A.card+p) :
    R.card ≤ (A ∩ R).card+p := by
  have h := card_le_card (union_subset sub small)
  have e := card_union_add_card_inter A R
  omega

lemma natural_rows {F : Finset D} (sub : F ⊆ upto D m)
    (enough : (upto D m).card ≤ F.card+p) :
    ∃ A ⊆ positive D m, (positive D m).card ≤ A.card+p ∧
      ∀ x ∈ A, ∃ j ∈ F, j.val = x := by
  let B := (upto D m).image Subtype.val
  have inj : Function.Injective (Subtype.val : D → ℕ) := Subtype.val_injective
  have small : positive D m ⊆ B := by
    intro x hx
    obtain ⟨mem,_,le⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨⟨x,mem⟩,upto_iff.mpr le,rfl⟩
  have big : B.card ≤ (F.image Subtype.val).card+p := by
    rw [show B = _ from rfl,card_image_of_injective _ inj,card_image_of_injective _ inj]
    exact enough
  refine ⟨_,inter_subset_right,intersect_size (image_mono Subtype.val sub) small big,?_⟩
  intro x hx
  exact mem_image.mp (mem_inter.mp hx).1

variable {K : Type} [Field K] [CharZero K] {P : Route K} {i a b z : ℕ}

def insert_sum (P : Route K) (i : ℕ) (D : Finset ℕ) (x y : ℕ) :=
  ∃ E, D ⊆ E ∧ State P (i+1) E ∧ x+y ∈ E

theorem natural_offers (h : Offers D m p q (possible P i D)) :
    ∃ A ⊆ positive D m, (positive D m).card ≤ A.card+p ∧
      ∀ x ∈ A, ∃ B ⊆ positive D m, (positive D m).card ≤ B.card+q ∧
        ∀ y ∈ B, insert_sum P i D x y := by
  obtain ⟨F,hf,lf,first⟩ := h
  obtain ⟨A,sub,enough,pre⟩ := natural_rows hf lf
  refine ⟨A,sub,enough,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := pre x hx
  obtain ⟨G,hg,lg,second⟩ := first j hj
  obtain ⟨B,inc,many,last⟩ := natural_rows hg lg
  refine ⟨B,inc,many,?_⟩
  intro y hy
  obtain ⟨k,hk,rfl⟩ := last y hy
  exact second k hk

theorem Selection.positive_pairs (h : Selection P i D a b z) :
    let A := positive D (threshold a b z)
    ∃ p q : ℕ, p+q ≤ P.loss ⊤ i - charge D a b z ∧
      ∃ F ⊆ A, A.card ≤ F.card+p ∧
        ∀ x ∈ F, ∃ G ⊆ A, A.card ≤ G.card+q ∧ ∀ y ∈ G, insert_sum P i D x y := by
  obtain ⟨p,q,cost,offers⟩ := h.special
  exact ⟨p,q,by omega,natural_offers offers⟩

end
end MultiplicationBudget.LocalFlags
