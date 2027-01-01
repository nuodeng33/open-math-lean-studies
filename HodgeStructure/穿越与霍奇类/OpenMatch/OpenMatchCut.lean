import OpenMatchEdge

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

def splice (p : ι → ι) (x y z : ι) : ι :=
  if p z = x then p y else if p z = y then p x else p z

theorem mates_left (hp : Pairs s p) (hx : x ∈ s) (h : p x ≠ y) :
    p x ∈ dropPair s x y :=
  dropped.mpr ⟨hp.stable hx,hp.move hx,h⟩

theorem mates_right (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s) (h : p x ≠ y) :
    p y ∈ dropPair s x y :=
  dropped.mpr ⟨hp.stable hy,mt (hp.exchange hx hy).mpr h,hp.move hy⟩

theorem splice_x (hp : Pairs s p) (hx : x ∈ s) :
    splice p x y (p x) = p y := by simp [splice,hp.back hx]

theorem splice_y (hp : Pairs s p) (hy : y ∈ s) (hne : x ≠ y) :
    splice p x y (p y) = p x := by simp [splice,hp.back hy,hne.symm]

theorem splice_keep (p : ι → ι) {z : ι} (h : p z ≠ x) (g : p z ≠ y) :
    splice p x y z = p z := by simp [splice,h,g]

end OpenMatch
