module

public import Packing.Differences

@[expose] public section
namespace MultiplicationBudget.WitnessRows
open Finset
noncomputable section

open scoped Pointwise
variable {A D C : Finset ℤ} {x y d : ℤ} {M R N : ℕ}

def row (A D : Finset ℤ) (x : ℤ) := D.filter fun d => x-d ∈ A

def sparse (A : Finset ℤ) (M : ℕ) :=
  ∀ t : ℤ, t ≠ 0 → ((A ×ˢ A).filter fun p => p.1-p.2=t).card ≤ M

lemma row_mem : d ∈ row A D x ↔ d ∈ D ∧ x-d ∈ A := mem_filter

lemma row_le (A D : Finset ℤ) (x : ℤ) : (row A D x).card ≤ D.card :=
  card_le_card (filter_subset ..)

lemma intersect (h : sparse A M) (ne : x ≠ y) (D : Finset ℤ) :
    (row A D x ∩ row A D y).card ≤ M := by
  apply le_trans _ (h (x-y) (sub_ne_zero.mpr ne))
  refine card_le_card_of_injOn (fun d => (x-d,y-d)) ?_ ?_
  · intro d hd
    obtain ⟨hx,hy⟩ := mem_inter.mp hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(row_mem.mp hx).2,(row_mem.mp hy).2⟩,
      by dsimp;omega⟩
  intro d _ e _ eq
  have h : x-d = x-e := congrArg Prod.fst eq
  omega

def count (A D C : Finset ℤ) (d : ℤ) := (C.filter fun x => d ∈ row A D x).card

lemma count_sum (A D C : Finset ℤ) :
    ∑ d ∈ D, count A D C d = ∑ x ∈ C, (row A D x).card := by
  simp only [count,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←card_filter]
  have eq : D.filter (fun d => d ∈ row A D x) = row A D x := by
    ext d
    simp [row]
  rw [eq]

lemma count_sq (A D C : Finset ℤ) :
    ∑ d ∈ D, count A D C d ^ 2 =
      ∑ x ∈ C, ∑ y ∈ C, (row A D x ∩ row A D y).card := by
  simp only [count,card_filter,sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have eq : row A D x ∩ row A D y = D.filter (fun d => d ∈ row A D x ∧ d ∈ row A D y) := by
    ext d
    simp [row]
    tauto
  rw [eq,card_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp_all

end
end MultiplicationBudget.WitnessRows
