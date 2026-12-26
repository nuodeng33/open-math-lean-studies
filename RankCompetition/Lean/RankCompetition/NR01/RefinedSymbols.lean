module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic

/-!
Constant-size sets with a common sum in a cyclic group differ
by at least two elements in each direction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

def weight (A : Finset (ZMod m)) : ZMod m := ∑ i ∈ A, i

theorem separated (A B : Finset (ZMod m)) (hne : A ≠ B)
    (hc : A.card = B.card) (hs : weight A = weight B) :
    1 < (A \ B).card := by
  have he : (A \ B).card = (B \ A).card := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B] at h₂
    omega
  by_contra! h
  have hh : ¬ (A \ B).card = 0 := by
    intro hz
    have hab : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    exact hne (eq_of_subset_of_card_le hab hc.ge)
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have count (P Q : Finset (ZMod m)) : weight (P \ Q) + weight (P ∩ Q) = weight P := by
    have e : P \ (P ∩ Q) = P \ Q := by ext x; simp
    simpa only [weight,e] using (sum_sdiff (f:=fun x : ZMod m => x) (show P ∩ Q ⊆ P from inter_subset_left))
  have hv := count A B
  have hu := count B A
  rw [inter_comm B] at hu
  have : weight (A \ B) = weight (B \ A) := add_right_cancel ((hv.trans hs).trans hu.symm)
  rw [ha,hb] at this
  have hab : a = b := by simpa [weight] using this
  have h₁ : a ∈ A \ B := by simp [ha]
  have h₂ : a ∈ B \ A := by simp [hb,hab]
  exact (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1

structure Symbols (m q : ℕ) where
  use : ZMod q → Finset (ZMod m)
  apart : ∀ {a b}, a ≠ b → 1 < (use a \ use b).card

theorem symbols [NeZero m] [NeZero q] (hm : m*q ≤ m.choose (m/2)) :
    Nonempty (Symbols m q) := by
  let L := powersetCard (m/2) (univ : Finset (ZMod m))
  obtain ⟨b,_,h⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=L) (f:=weight) (n:=q) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa [L,card_powersetCard,ZMod.card] using hm)
  let S := L.filter fun A => weight A = b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ZMod q) ≤ Fintype.card S by rw [ZMod.card,Fintype.card_coe];exact h)
  have hw (x : ZMod q) : (e x).val.card = m/2 ∧ weight (e x).val = b := by
    obtain ⟨ha,hb⟩ := mem_filter.mp (e x).property
    exact ⟨(mem_powersetCard.mp ha).2,hb⟩
  refine ⟨⟨fun i => (e i).val,?_⟩⟩
  intro a b hab
  exact separated _ _ (fun h => hab (e.injective (Subtype.ext h)))
    ((hw a).1.trans (hw b).1.symm) ((hw a).2.trans (hw b).2.symm)

end RankCompetition.NR01.Refined
