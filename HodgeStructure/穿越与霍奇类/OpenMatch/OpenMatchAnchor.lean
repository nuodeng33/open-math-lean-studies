import OpenMatchFinal

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem away_pair {z : ι} (hq : Pairs s q) (hz : z ∈ s)
    (hs : 2 < s.card) :
    ∃ x y, x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ q x = y ∧ z ∈ dropPair s x y := by
  have hy := hq.stable hz
  have hc := drop_size hz hy (hq.move hz).symm
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < (dropPair s z (q z)).card by omega)
  obtain ⟨ht,h1,h2⟩ := dropped.mp hx
  refine ⟨x,q x,ht,hq.stable ht,(hq.move ht).symm,rfl,?_⟩
  refine dropped.mpr ⟨hz,h1.symm,?_⟩
  intro e
  exact h2 ((hq.exchange ht hz).mp e.symm).symm

end OpenMatch
