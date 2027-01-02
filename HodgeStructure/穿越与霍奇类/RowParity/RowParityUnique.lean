import RowParityEquality

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem critical_at (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {j : κ} (hj : j ∈ s) {x : ι} (hx : x ∈ u) :
    Critical f (u.filter fun y => f y j = f x j) (s.erase j) := by
  constructor
  · intro hg
    have he := hg (f x)
    rw [one_filter (notMem_erase _ _), insert_erase hj, Function.update_eq_self,
      sole_cell h hc hx,card_singleton,Nat.even_iff] at he
    omega
  · intro t ht
    exact (split_good (show j ∉ t from fun hm => notMem_erase _ _ (ht.1 hm))
      (h.2 _ (insert_proper hj ht)) (f x j)).1

theorem neighbor (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    {j : κ} (hj : j ∈ s) {x : ι} (hx : x ∈ u) :
    ∃ y ∈ u, f y j ≠ f x j ∧ Agrees f (s.erase j) y (f x) := by
  obtain ⟨y,hy,he,ha⟩ := partner (h.2 _ (erase_ssubset hj)) hx
  refine ⟨y,hy,fun eq => he (no_duplicate h hc hx hy ?_),ha⟩
  intro i hi
  by_cases hit : i = j
  · exact hit.symm ▸ eq
  · exact ha i (mem_erase.mpr ⟨hit,hi⟩)

end RowParity
