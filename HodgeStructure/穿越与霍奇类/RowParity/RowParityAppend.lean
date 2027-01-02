import RowParityForbidden

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B ρ : Type*} [Fintype ι] [Fintype ρ]
  {f : ι → κ → B} {g : ρ → κ → B} {s : Finset κ}

theorem append_cells (f : ι → κ → B) (g : ρ → κ → B) (s : Finset κ) (a : κ → B) :
    cell (Sum.elim f g) univ s a = (cell f univ s a).disjSum (cell g univ s a) := by
  ext i
  cases i <;> simp [cell_in,Agrees]

theorem append_even (hg : Good g univ s) :
    Good (Sum.elim f g) univ s ↔ Good f univ s := by
  unfold Good
  apply forall_congr'
  intro a
  rw [append_cells,card_disjSum,Nat.even_add]
  simp [hg a]

theorem append_pair (hg : Paired g univ s) :
    Paired (Sum.elim f g) univ s ↔ Paired f univ s := by
  rw [←good_iff_paired,←good_iff_paired]
  exact append_even (good_iff_paired.mpr hg)

end RowParity
