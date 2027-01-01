import OpenMatchRestrict

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

theorem linked_splice (hp : Pairs s p) (hq : Pairs s q)
    (hx : x ∈ s) (hy : y ∈ s) (he : q x = y) (hd : p x ≠ y) :
    Linked s p q ↔ Linked (dropPair s x y) (splice p x y) q :=
  ⟨linked_smaller hp hq hx hy he hd,linked_larger hp hx hy he hd⟩

omit [DecidableEq ι] in
theorem fixed_edge (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s) (h : p x = y) :
    Fixed s p (fun i => i = x ∨ i = y) := by
  intro i hi
  have he : p y = x := (hp.exchange hx hy).mp h
  change p i = x ∨ p i = y ↔ _
  rw [hp.exchange hi hx,hp.exchange hi hy,h,he]
  simp [or_comm,eq_comm]

theorem not_linked (hp : Pairs s p) (hq : Pairs s q) (hx : x ∈ s) (hy : y ∈ s)
    (hs : 2 < s.card) (h : p x = y) (he : q x = y) : ¬Linked s p q := by
  intro hl
  have hn : x ≠ y := he ▸ (hq.move hx).symm
  have hc := drop_size hx hy hn
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (dropPair s x y).card by omega)
  obtain ⟨hzs,hzx,hzy⟩ := dropped.mp hz
  have hh := hl _ (fixed_edge hp hx hy h) (fixed_edge hq hx hy he) x hx z hzs
  exact (hh.mp (.inl rfl)).elim hzx hzy

end OpenMatch
