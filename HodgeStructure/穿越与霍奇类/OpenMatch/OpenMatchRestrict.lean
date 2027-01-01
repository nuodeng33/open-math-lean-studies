import OpenMatchExtend

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem linked_smaller (hp : Pairs s p) (hq : Pairs s q)
    (hx : x ∈ s) (hy : y ∈ s) (he : q x = y) (hd : p x ≠ y)
    (h : Linked s p q) : Linked (dropPair s x y) (splice p x y) q := by
  intro f fp fq i hi j hj
  have h' := h _ (paint_p hp hx hy hd fp) (paint_q hq hx he fq)
    i (dropped.mp hi).1 j (dropped.mp hj).1
  rw [painted hi,painted hj] at h'
  exact h'

theorem linked_larger (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s)
    (he : q x = y) (hd : p x ≠ y) (h : Linked (dropPair s x y) (splice p x y) q) :
    Linked s p q := by
  intro f fp fq
  have hxy := fq x hx
  rw [he] at hxy
  have hr := h f (agree_splice fp hx hy hxy.symm) (agree_drop fq)
  have all : ∀ i ∈ s, f i ↔ f x := by
    intro i hi
    by_cases e : i = x
    · rw [e]
    by_cases e' : i = y
    · rw [e']
      exact hxy
    exact (hr i (dropped.mpr ⟨hi,e,e'⟩) _ (mates_left hp hx hd)).trans (fp x hx)
  exact fun i hi j hj => (all i hi).trans (all j hj).symm

end OpenMatch
