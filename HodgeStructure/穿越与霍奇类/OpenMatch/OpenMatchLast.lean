import OpenMatchModel

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {D : System ι M} {L : M →ₗ[ℚ] M}

theorem remove_hit (hq : Pairs s q) (hx : x ∈ s) (hy : y ∈ s) (hn : x ≠ y)
    (he : q x = y) (hs : 2 < s.card) (ht : Tests D (dropPair s x y) q L)
    (hp : Pairs s p) (hd : p x ≠ y) :
    L (D.cap x y (D.value s p)) = bit s p q • D.pair := by
  rw [D.join hp hs hx hy hn hd,ht _ (spliced hp hx hy hn hd),
    bit_drop hp hq hx hy he hd]

theorem remove_loop (hq : Pairs s q) (hx : x ∈ s) (hy : y ∈ s) (hn : x ≠ y)
    (he : q x = y) (hs : 2 < s.card) (hp : Pairs s p) (e : p x = y) :
    L (D.cap x y (D.value s p)) = bit s p q • D.pair := by
  rw [D.loop hp hs hx hy hn e,map_zero,miss (not_linked hp hq hx hy hs e he),zero_smul]

end OpenMatch
