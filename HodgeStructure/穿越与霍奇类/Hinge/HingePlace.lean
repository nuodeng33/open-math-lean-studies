import HingeCharacters
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

open Finset
open scoped Classical
namespace Hinge

variable {I : Type*} [Fintype I] {l : ℕ}

def layout (u : I → ℕ) (z : I → ℤ) (l : ℕ) :=
  ∃ A B : I → Finset (Fin l),
    (∀ i, (A i).card = u i) ∧ (Set.univ.PairwiseDisjoint A) ∧
    (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, 2*((B i).card:ℤ)-l=z i)

theorem room (u : I → ℕ) (sum : ∑ i, u i ≤ l) :
    ∃ A : I → Finset (Fin l), (∀ i, (A i).card = u i) ∧ Set.univ.PairwiseDisjoint A := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Σ i, Fin (u i)) ≤ Fintype.card (Fin l) by simpa using sum)
  let a (i : I) (j : Fin (u i)) := f ⟨i,j⟩
  let A := fun i => Finset.univ.image (a i)
  refine ⟨A, ?_, ?_⟩
  · intro i
    have hi : Function.Injective (a i) := by
      intro x y e
      have z : (⟨i,x⟩ : Σ i, Fin (u i)) = ⟨i,y⟩ := f.injective e
      simpa using z
    simpa [A] using card_image_of_injective Finset.univ hi
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro k hk hj
    obtain ⟨x,_,hx⟩ := mem_image.mp hk
    obtain ⟨y,_,hy⟩ := mem_image.mp hj
    exact ne (congrArg Sigma.fst (f.injective (hx.trans hy.symm)))

theorem fit (u : I → ℕ) (z : I → ℤ) :
    layout u z l ↔ (∑ i, u i) ≤ l ∧
       ∀ i, -(l:ℤ) ≤ z i ∧ z i + 2*u i ≤ l ∧ (z i-l)%2 = 0 := by
  constructor
  · rintro ⟨A,B,c,e,t,h⟩
    constructor
    · have b := card_le_univ (Finset.univ.biUnion A)
      rw [card_biUnion (by simpa using e)] at b
      simpa only [Fintype.card_fin,c] using b
    · intro i
      have r := card_le_univ (A i ∪ B i)
      rw [card_union_of_disjoint (t i), c, Fintype.card_fin] at r
      have w := h i
      omega
  · rintro ⟨s,h⟩
    obtain ⟨A,c,e⟩ := room u s
    let b (i : I) := ((z i + l) / 2).toNat
    have r : ∀ i, b i ≤ (A i)ᶜ.card := by
      intro i
      rw [card_compl, c, Fintype.card_fin]
      have w := h i
      dsimp only [b]
      omega
    choose B sb cb using fun i => exists_subset_card_eq (r i)
    refine ⟨A,B,c,e,fun i => subset_compl_iff_disjoint_left.mp (sb i),?_⟩
    intro i
    have w := h i
    rw [cb]
    dsimp only [b]
    omega

end Hinge
