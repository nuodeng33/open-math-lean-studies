import RowParityRemove

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem partner (h : Good f u s) {x : ι} (hx : x ∈ u) :
    ∃ y ∈ u, y ≠ x ∧ Agrees f s y (f x) := by
  by_contra he
  have hc : cell f u s (f x) = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨h1,h2⟩ := cell_in.mp hy
      exact by_contra fun h' => he ⟨y,h1,h',h2⟩
    · rintro rfl
      exact self_cell hx
  have ha := h (f x)
  rw [hc, card_singleton, Nat.even_iff] at ha
  omega

theorem cut_lt {x : ι} (hx : x ∈ u) (y : ι) :
    (u.erase x).erase y ⊂ u :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)

end RowParity
