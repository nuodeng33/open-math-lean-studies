import FlipCountPair

namespace FlipCount

open Finset Polynomial

variable {ι : Type*} [DecidableEq ι]

theorem coord {s t : Finset ι} (hs : s.card = 145) (ht : t ⊆ s) :
    ((powersetCard t.card s).card:ℤ) *
        (∑ u ∈ powersetCard 124 s, (-1:ℤ)^(u ∩ t).card) =
    ((powersetCard 124 s).card:ℤ) * P.coeff t.card := by
  rw [pairing (mem_powersetCard.mpr ⟨ht,rfl⟩), exchange, hs]
  rfl

theorem comparison {s t : Finset ι} (hs : s.card = 145) (ht : t ⊆ s) :
    ((powersetCard t.card s).card:ℤ) *
        (∑ u ∈ powersetCard 124 s, (-1:ℤ)^(u ∩ t).card) ≠ 0 := by
  rw [coord hs ht]
  have hl : 124 ≤ s.card := by omega
  have hn := card_pos.mpr (powersetCard_nonempty_of_le hl)
  exact mul_ne_zero (Int.natCast_ne_zero.mpr hn.ne')
    (flip_count _ (hs ▸ card_le_card ht))

end FlipCount
