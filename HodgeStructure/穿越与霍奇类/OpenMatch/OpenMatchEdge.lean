import OpenMatchShape

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

def dropPair (s : Finset ι) (x y : ι) : Finset ι := (s.erase x).erase y

theorem dropped {z : ι} :
    z ∈ dropPair s x y ↔ z ∈ s ∧ z ≠ x ∧ z ≠ y := by
  simp only [dropPair,mem_erase]
  tauto

theorem drop_size (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    (dropPair s x y).card = s.card - 2 := by
  unfold dropPair
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx]
  omega

theorem mate_remains (hq : Pairs s q) (hx : x ∈ s) (hqxy : q x = y)
    {z : ι} (hz : z ∈ dropPair s x y) :
    q z ∈ dropPair s x y := by
  obtain ⟨hs,hx',hy'⟩ := dropped.mp hz
  refine dropped.mpr ⟨hq.stable hs,fun h => ?_,fun h => ?_⟩
  · exact hy' ((hq.exchange hs hx).mp h |>.symm.trans hqxy)
  · exact hx' ((hq.inject hs hx).mp (h.trans hqxy.symm))

theorem drop_mates (hq : Pairs s q) (hx : x ∈ s) (hqxy : q x = y) :
    Pairs (dropPair s x y) q :=
  ⟨fun hz => mate_remains hq hx hqxy hz,fun hz => hq.back (dropped.mp hz).1,
    fun hz => hq.move (dropped.mp hz).1⟩

end OpenMatch
