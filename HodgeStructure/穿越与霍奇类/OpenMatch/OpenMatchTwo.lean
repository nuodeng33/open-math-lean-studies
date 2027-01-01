import OpenMatchConnected

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem two_vertices (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) (hs : s.card = 2) :
    s = {x,y} := by
  have h : ({x,y}:Finset ι) ⊆ s := by
    intro i hi
    rw [mem_insert,mem_singleton] at hi
    rcases hi with e | e
    · exact e ▸ hx
    · exact e ▸ hy
  exact (eq_of_subset_of_card_le h (by simp [hs,hne])).symm

theorem linked_two (hq : Pairs s q) (hx : x ∈ s) (hs : s.card = 2) :
    Linked s p q := by
  intro f _ fq
  have he := two_vertices hx (hq.stable hx) (hq.move hx).symm hs
  have h : ∀ i ∈ s, f i ↔ f x := by
    intro i hi
    rw [he,mem_insert,mem_singleton] at hi
    rcases hi with e | e
    · rw [e]
    · rw [e]
      exact fq x hx
  exact fun i hi j hj => (h i hi).trans (h j hj).symm

end OpenMatch
