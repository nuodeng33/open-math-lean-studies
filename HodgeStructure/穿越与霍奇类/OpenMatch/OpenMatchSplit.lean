import OpenMatchTwo

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

omit [DecidableEq ι] in
theorem first_pair (hq : Pairs s q) (hs : 2 ≤ s.card) :
    ∃ x y, x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ q x = y := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  exact ⟨x,q x,hx,hq.stable hx,(hq.move hx).symm,rfl⟩

theorem two_less (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) {k : ℕ}
    (hs : s.card = 2*(k+1)+2) :
    (dropPair s x y).card = 2*k+2 := by
  rw [drop_size hx hy hne,hs]
  omega

end OpenMatch
