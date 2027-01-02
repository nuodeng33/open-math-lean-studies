import RowParitySplit

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


def Critical (f : ι → κ → B) (u : Finset ι) (s : Finset κ) :=
  ¬ Good f u s ∧ ∀ t, t ⊂ s → Good f u t

theorem split_bad {j : κ} (hj : j ∈ s) (h : Critical f u s) :
    ∃ b, ¬ Good f (u.filter fun x => f x j = b) (s.erase j) ∧
      ¬ Good f (u.filter fun x => f x j ≠ b) (s.erase j) := by
  obtain ⟨a,ha⟩ := not_forall.mp h.1
  have hn : ¬ Even (cell f (u.filter fun x => f x j = a j) (s.erase j) a).card := by
    rw [one_filter (notMem_erase _ _),insert_erase hj,Function.update_eq_self]
    exact ha
  have ht := h.2 _ (erase_ssubset hj) a
  refine ⟨a j,fun h1 => hn (h1 a),fun h2 => hn ?_⟩
  exact (even_second (row_partition (f := f) (s := s.erase j) (u := u)
    (fun x => f x j = a j) a) ht).mp (h2 a)

theorem insert_proper {j : κ} (hj : j ∈ s) {t : Finset κ} (ht : t ⊂ s.erase j) :
    insert j t ⊂ s := by
  have hi : insert j t ⊆ s := insert_subset hj (Finset.Subset.trans ht.1 (erase_subset _ _))
  refine ⟨hi,fun e => ht.2 ?_⟩
  intro x hx
  obtain ⟨hxj,hxs⟩ := mem_erase.mp hx
  exact (mem_insert.mp (e hxs)).resolve_left hxj

end RowParity
