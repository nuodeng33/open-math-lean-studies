import OpenMatchAgreement

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

def paint (p : ι → ι) (x y : ι) (f : ι → Prop) (z : ι) : Prop :=
  if z = x ∨ z = y then f (p x) else f z

theorem painted {f : ι → Prop} {i : ι} (hi : i ∈ dropPair s x y) :
    paint p x y f i ↔ f i := by
  obtain ⟨_,h1,h2⟩ := dropped.mp hi
  simp [paint,h1,h2]

theorem paint_q {f : ι → Prop} (hq : Pairs s q)
    (hx : x ∈ s) (he : q x = y) (fq : Fixed (dropPair s x y) q f) :
    Fixed s q (paint p x y f) := by
  intro i hi
  by_cases h1 : i = x
  · simp [paint,h1,he]
  by_cases h2 : i = y
  · have h : q y = x := he ▸ hq.back hx
    simp [paint,h2,h]
  have hs : i ∈ dropPair s x y := dropped.mpr ⟨hi,h1,h2⟩
  rw [painted (mate_remains hq hx he hs),painted hs]
  exact fq i hs

end OpenMatch
