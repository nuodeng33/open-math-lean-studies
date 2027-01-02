import RowParityBreak

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem split_critical {j : κ} (hj : j ∈ s) (h : Critical f u s) :
    ∃ b, Critical f (u.filter fun x => f x j = b) (s.erase j) ∧
      Critical f (u.filter fun x => f x j ≠ b) (s.erase j) := by
  obtain ⟨b,hb,hnb⟩ := split_bad hj h
  have hs (t : Finset κ) (ht : t ⊂ s.erase j) :=
    split_good (show j ∉ t from fun hm => notMem_erase _ _ (ht.1 hm))
      (h.2 _ (insert_proper hj ht)) b
  exact ⟨b,⟨hb,fun t ht => (hs t ht).1⟩,⟨hnb,fun t ht => (hs t ht).2⟩⟩

theorem size (h : Critical f u s) : 2 ^ s.card ≤ u.card := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj⟩ := hs
      obtain ⟨b,hb,hnb⟩ := split_critical hj h
      have h1 := ih _ (erase_ssubset hj) hb
      have h2 := ih _ (erase_ssubset hj) hnb
      have hz : s.card = (s.erase j).card + 1 := by
        rw [card_erase_of_mem hj]
        have hp := card_pos.mpr ⟨j,hj⟩
        omega
      rw [hz,pow_succ,mul_two]
      exact (Nat.add_le_add h1 h2).trans_eq (card_filter_add_card_filter_not _)
    · have hu : u.Nonempty := by
        by_contra he
        apply h.1
        rw [not_nonempty_iff_eq_empty.mp he]
        intro a
        simp [cell]
      rw [not_nonempty_iff_eq_empty.mp hs,card_empty,pow_zero]
      exact card_pos.mpr hu

end RowParity
