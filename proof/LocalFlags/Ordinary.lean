module

public import LocalFlags.Counts

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset Module

variable {L : Type} [Field L] [CharZero L] {D : Finset ℕ}
  {f g : L[X]} {w : D → ℕ → L} {S : Directions L} {a b : D} {z c : ℕ}

def remnant (S : Directions L) (D : Finset ℕ) (f : L[X]) :=
  S ⊓ (axes (coordinates D f)).ker

lemma read_bound {x : D → L} {A : Finset D}
    (h : ∀ d ∈ S, (∀ i ∈ A, d (x i) = 0) → ∀ i, d (x i) = 0) :
    variation S x ≤ A.card := by
  rw [← Fintype.card_coe A]
  refine variation_le S (axes x) (fun i : A => x i.val) ?_
  exact fun d hd he => funext (h d hd (fun i hi => he ⟨i,hi⟩))

lemma Data.first_bound (h : Data S w a b z f g) :
    variation S (coordinates D f)+1 ≤ (upto D a.val).card := by
  have mem : a ∈ upto D a.val := upto_iff.mpr le_rfl
  rw [←card_erase_add_one mem]
  apply Nat.add_le_add_right
  apply read_bound
  intro d _ kill i
  rcases eq_or_ne i a with rfl|ne
  · rw [coordinates,h.top₁,d.map_one_eq_zero]
  rcases le_or_gt i.val a.val with lo|hi
  · exact kill i (mem_erase.mpr ⟨ne,upto_iff.mpr lo⟩)
  rw [coordinates,coeff_eq_zero_of_natDegree_lt (h.deg₁.trans_lt hi),map_zero]

lemma Data.second_bound (h : Data S w a b z f g) :
    variation (remnant S D f) (coordinates D g)+1 ≤ (usable D a.val b.val z).card := by
  rw [←card_erase_add_one h.second_present]
  apply Nat.add_le_add_right
  apply read_bound
  intro d hd kill i
  by_contra bad
  have nz : vary d g ≠ 0 := fun he => bad (by rw [coordinates,←coeff_vary,he,coeff_zero])
  obtain ⟨j,hj,eq,ne⟩ := h.allowed_degree hd nz
  have seen := kill j (mem_erase.mpr ⟨ne,hj⟩)
  have live : (vary d g).coeff (vary d g).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
  exact live (by rw [eq,coeff_vary];exact seen)

def slack (S : Directions L) (D : Finset ℕ) (f : L[X]) (i : D) :=
  (upto D i.val).card-(variation S (coordinates D f)+1)

def unused (S : Directions L) (D : Finset ℕ) (f g : L[X]) (a b : D) (z : ℕ) :=
  (usable D a.val b.val z).card-(variation (remnant S D f) (coordinates D g)+1)

/-- The refined charge counts absent rows of the product only for
the smaller input. Its two independent slack terms are retained. -/
theorem Data.account (h : Data S w a b z f g)
    (rank : 2*D.card ≤ c + joint S (coordinates D f) (coordinates D g) + 2) :
    charge D a.val b.val z + slack S D f a + unused S D f g a b z ≤ c := by
  have hf := h.first_bound
  have hg := h.second_bound
  have cost := counts h.lead
  rw [joint_eq] at rank
  unfold slack unused remnant at *
  omega

end
end MultiplicationBudget.LocalFlags
