import OpenMatchCut

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem spliced_one (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (h : p x ≠ y) {z : ι} (hz : z ∈ dropPair s x y) :
    splice p x y z ∈ dropPair s x y ∧ splice p x y (splice p x y z) = z ∧
      splice p x y z ≠ z := by
  obtain ⟨hs,hnx,hny⟩ := dropped.mp hz
  have hab : p x ≠ p y := mt (hp.inject hx hy).mp hne
  by_cases eh : p z = x
  · rw [(hp.exchange hs hx).mp eh |>.symm,splice_x hp hx,splice_y hp hy hne]
    exact ⟨mates_right hp hx hy h,rfl,hab.symm⟩
  by_cases eg : p z = y
  · rw [(hp.exchange hs hy).mp eg |>.symm,splice_y hp hy hne,splice_x hp hx]
    exact ⟨mates_left hp hx h,rfl,hab⟩
  rw [splice_keep p eh eg,splice_keep p (by rw [hp.back hs];exact hnx)
    (by rw [hp.back hs];exact hny)]
  exact ⟨dropped.mpr ⟨hp.stable hs,eh,eg⟩, hp.back hs,hp.move hs⟩

theorem spliced (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (h : p x ≠ y) : Pairs (dropPair s x y) (splice p x y) :=
  ⟨fun hz => (spliced_one hp hx hy hne h hz).1,
    fun hz => (spliced_one hp hx hy hne h hz).2.1,
    fun hz => (spliced_one hp hx hy hne h hz).2.2⟩

end OpenMatch
