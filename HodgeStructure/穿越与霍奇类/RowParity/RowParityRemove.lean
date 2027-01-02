import RowParityBase

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem cut_cells {x y : ι} (hx : x ∈ u) (hy : y ∈ u) (hneq : y ≠ x)
    (e : Agrees f s y (f x)) (a : κ → B) :
    Even (cell f ((u.erase x).erase y) s a).card ↔ Even (cell f u s a).card := by
  have hc : cell f ((u.erase x).erase y) s a = ((cell f u s a).erase x).erase y := by
    ext z
    simp only [cell_in, mem_erase, and_assoc]
  rw [hc]
  by_cases ha : Agrees f s x a
  · have h1 := card_erase_of_mem (cell_in.mpr ⟨hx, ha⟩)
    have h2 := card_erase_of_mem (mem_erase.mpr ⟨hneq,
      cell_in.mpr ⟨hy,(agrees_swap e).mpr ha⟩⟩)
    have h3 := card_pos.mpr ⟨y,mem_erase.mpr ⟨hneq,
      cell_in.mpr ⟨hy,(agrees_swap e).mpr ha⟩⟩⟩
    rw [Nat.even_iff, Nat.even_iff]
    omega
  · have h1 : x ∉ cell f u s a := fun h => ha (cell_in.mp h).2
    have h2 : y ∉ cell f u s a := fun h => ha ((agrees_swap e).mp (cell_in.mp h).2)
    rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2]

theorem cut_good {x y : ι} (hx : x ∈ u) (hy : y ∈ u) (hneq : y ≠ x)
    (e : Agrees f s y (f x)) :
    Good f ((u.erase x).erase y) s ↔ Good f u s :=
  forall_congr' (cut_cells hx hy hneq e)

end RowParity
