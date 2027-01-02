import RowParityNinety

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem cut_critical (h : Critical f u s) {x y : ι}
    (hx : x ∈ u) (hy : y ∈ u) (hne : y ≠ x) (e : Agrees f s y (f x)) :
    Critical f ((u.erase x).erase y) s := by
  refine ⟨fun hg => h.1 ((cut_good hx hy hne e).mp hg),fun t ht => ?_⟩
  exact (cut_good hx hy hne (s := t) (fun j hj => e j (ht.1 hj))).mpr (h.2 t ht)

theorem no_duplicate (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {x y : ι} (hx : x ∈ u) (hy : y ∈ u) (e : Agrees f s y (f x)) : y = x := by
  by_contra he
  have hcut := size (cut_critical h hx hy he e)
  have hlt := card_lt_card (cut_lt hx y)
  omega

theorem sole_cell (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {x : ι} (hx : x ∈ u) : cell f u s (f x) = {x} := by
  ext y
  rw [mem_singleton]
  constructor
  · intro hy
    exact no_duplicate h hc hx (cell_in.mp hy).1 (cell_in.mp hy).2
  · rintro rfl
    exact self_cell hx

end RowParity
