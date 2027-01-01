import OpenMatchSplice

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem agree_splice {f : ι → Prop} (fp : Fixed s p f) (hx : x ∈ s) (hy : y ∈ s)
    (e : f x ↔ f y) : Fixed (dropPair s x y) (splice p x y) f := by
  intro z hz
  have h := fp z (dropped.mp hz).1
  by_cases h1 : p z = x
  · rw [h1] at h
    rw [splice,ite_eq_left h1]
    exact (fp y hy).trans (e.symm.trans h)
  by_cases h2 : p z = y
  · rw [h2] at h
    rw [splice,ite_eq_right h1,ite_eq_left h2]
    exact (fp x hx).trans (e.trans h)
  rw [splice_keep p h1 h2]
  exact h

theorem agree_drop {f : ι → Prop} (fq : Fixed s q f) :
    Fixed (dropPair s x y) q f :=
  fun i h => fq i (dropped.mp h).1

end OpenMatch
