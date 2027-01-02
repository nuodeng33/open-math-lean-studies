import RowParityExhaust

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem assemble (h : Critical f u s) (hc : u.card = 2 ^ s.card)
    (a : κ → B) {t : Finset κ} (ht : t ⊆ s)
    (ha : ∀ j ∈ t, ∃ x ∈ u, f x j = a j) : ∃ x ∈ u, Agrees f t x a := by
  induction t using Finset.induction_on with
  | empty =>
    have hp : 0 < u.card := by rw [hc]; exact Nat.pow_pos (by decide)
    obtain ⟨x,hx⟩ := card_pos.mp hp
    exact ⟨x,hx,by simp [Agrees]⟩
  | @insert j t hj ih =>
    have hs : j ∈ s := ht (mem_insert_self _ _)
    obtain ⟨x,hx,he⟩ := ih (fun i hi => ht (mem_insert_of_mem hi))
      (fun i hi => ha i (mem_insert_of_mem hi))
    by_cases eq : f x j = a j
    · refine ⟨x,hx,fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|hm
      · exact eq
      · exact he _ hm
    obtain ⟨y,hy,hne,hfy⟩ := neighbor h hc hs hx
    obtain ⟨z,hz,hfz⟩ := ha j (mem_insert_self _ _)
    have htj := only_two h hc hs hx hy hne hz (show f z j ≠ f x j by rwa [hfz,ne_comm])
    refine ⟨y,hy,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hm
    · exact htj.symm.trans hfz
    · have hij : i ≠ j := by rintro rfl; exact hj hm
      exact (hfy i (mem_erase.mpr ⟨hij, ht hi⟩)).trans (he _ hm)

end RowParity
