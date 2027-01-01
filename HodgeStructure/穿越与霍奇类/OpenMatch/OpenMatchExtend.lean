import OpenMatchPaint

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem paint_p {f : ι → Prop} (hp : Pairs s p)
    (hx : x ∈ s) (hy : y ∈ s) (h : p x ≠ y)
    (fp : Fixed (dropPair s x y) (splice p x y) f) :
    Fixed s p (paint p x y f) := by
  have hl := mates_left hp hx h
  have hr := mates_right hp hx hy h
  have hab := fp (p x) hl
  rw [splice_x hp hx] at hab
  intro i hi
  by_cases g1 : i = x
  · subst i
    rw [painted hl]
    simp [paint]
  by_cases g2 : i = y
  · subst i
    rw [painted hr,hab]
    simp [paint]
  have hs : i ∈ dropPair s x y := dropped.mpr ⟨hi,g1,g2⟩
  rw [painted hs]
  by_cases v : p i = x
  · rw [(hp.exchange hi hx).mp v |>.symm,hp.back hx]
    simp [paint]
  by_cases w : p i = y
  · rw [(hp.exchange hi hy).mp w |>.symm,hp.back hy,hab]
    simp [paint]
  have hm := fp i hs
  rw [splice_keep p v w] at hm
  rw [painted (dropped.mpr ⟨hp.stable hi,v,w⟩)]
  exact hm

end OpenMatch
