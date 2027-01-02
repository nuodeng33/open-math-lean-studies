import RowParityPair

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem row_partition (p : ι → Prop) (a : κ → B) :
    (cell f (u.filter p) s a).card + (cell f (u.filter fun x => ¬p x) s a).card =
      (cell f u s a).card := by
  have aux : ∀ (q : ι → Prop) [DecidablePred q], cell f (u.filter q) s a = (cell f u s a).filter q := by
    intro q _
    ext x
    simp only [cell_in,mem_filter,and_assoc,and_comm]
  rw [aux,aux]
  exact card_filter_add_card_filter_not p

theorem one_filter {j : κ} (hj : j ∉ s) (b : B) (a : κ → B) :
    cell f (u.filter fun x => f x j = b) s a =
      cell f u (insert j s) (Function.update a j b) := by
  ext x
  rw [cell_in,mem_filter,cell_in]
  constructor
  · rintro ⟨⟨hx,hb⟩,he⟩
    refine ⟨hx,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hak
    · simpa using hb
    · rw [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj hak)]
      exact he _ hak
  · rintro ⟨hx,he⟩
    refine ⟨⟨hx,?_⟩,fun i hi => ?_⟩
    · simpa using he j (mem_insert_self _ _)
    · have eq := he i (mem_insert_of_mem hi)
      rwa [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj hi)] at eq

end RowParity
