module

public import LocalFlags.Specialize

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset

def upto (D : Finset ℕ) (a : ℕ) := univ.filter fun i : D => i.val ≤ a
def above (D : Finset ℕ) (a : ℕ) := univ.filter fun i : D => a < i.val
def missing (D : Finset ℕ) (a b z : ℕ) :=
  univ.filter fun i : D => 0 < i.val ∧ i.val < b ∧ z < a+i.val ∧ a+i.val ∉ D

def charge (D : Finset ℕ) (a b z : ℕ) :=
  (above D a).card+(above D b).card+(missing D a b z).card

def threshold (a b z : ℕ) := min b (z-a)

variable {D : Finset ℕ} {a b : D} {z m n : ℕ}

lemma upto_iff {i : D} : i ∈ upto D m ↔ i.val ≤ m := by simp [upto]

lemma usable_iff {i : D} : i ∈ usable D a.val b.val z ↔
    i.val ≤ b.val ∧ (a.val+i.val ≤ z ∨ a.val+i.val ∈ D) := by simp [usable]

lemma upto_mono (h : m ≤ n) : upto D m ⊆ upto D n :=
  fun _ hit => upto_iff.mpr ((upto_iff.mp hit).trans h)

lemma upto_size (D : Finset ℕ) (m : ℕ) :
    (upto D m).card+(above D m).card = D.card := by
  simpa only [upto,above,not_le,card_univ,Fintype.card_coe] using
    card_filter_add_card_filter_not (s := univ) (fun i : D => i.val ≤ m)

lemma available_iff (lead : a.val+b.val ≤ z ∨ a.val+b.val ∈ D) {i : D} :
    i ∈ missing D a.val b.val z ↔
      i ∈ upto D b.val ∧ ¬ (a.val+i.val ≤ z ∨ a.val+i.val ∈ D) := by
  simp only [missing,mem_filter,mem_univ,true_and,upto_iff,not_or,not_le]
  constructor
  · exact fun h => ⟨h.2.1.le,h.2.2⟩
  rintro ⟨lo,hi,out⟩
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun he => out (by rw [he,add_zero];exact a.property))
  have ne : i.val ≠ b.val := fun he => by
    rw [he] at hi out
    exact out (lead.resolve_left hi.not_ge)
  exact ⟨pos,lt_of_le_of_ne lo ne,hi,out⟩

lemma counts (lead : a.val+b.val ≤ z ∨ a.val+b.val ∈ D) :
    charge D a.val b.val z + (upto D a.val).card + (usable D a.val b.val z).card =
      2*D.card := by
  have eq : usable D a.val b.val z = (upto D b.val).filter
      (fun i => a.val+i.val ≤ z ∨ a.val+i.val ∈ D) := by
    ext i
    rw [usable_iff,mem_filter,upto_iff]
  have ex : missing D a.val b.val z = (upto D b.val).filter
      (fun i => ¬(a.val+i.val ≤ z ∨ a.val+i.val ∈ D)) := by
    ext i
    rw [available_iff lead,mem_filter]
  have split := card_filter_add_card_filter_not (s := upto D b.val)
    (fun i => a.val+i.val ≤ z ∨ a.val+i.val ∈ D)
  have one := upto_size D a.val
  have two := upto_size D b.val
  rw [charge,eq,ex]
  omega

lemma low_allowed :
    upto D (threshold a.val b.val z) ⊆ usable D a.val b.val z := by
  intro i hi
  have lo := upto_iff.mp hi
  unfold threshold at lo
  apply usable_iff.mpr
  refine ⟨by omega,?_⟩
  by_cases zero : i.val = 0
  · right
    rw [zero,add_zero]
    exact a.property
  exact Or.inl (by omega)

end
end MultiplicationBudget.LocalFlags
