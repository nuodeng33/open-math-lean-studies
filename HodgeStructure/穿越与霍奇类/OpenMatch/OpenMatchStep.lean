import OpenMatchLast

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem test_next {D : System ι M} {L : M →ₗ[ℚ] M}
    (hq : Pairs s q) (hx : x ∈ s) (hy : y ∈ s) (hn : x ≠ y)
    (he : q x = y) (hs : 2 < s.card) (ht : Tests D (dropPair s x y) q L) :
    Tests D s q (L.comp (D.cap x y)) := by
  intro p hp
  rw [LinearMap.comp_apply]
  by_cases e : p x = y
  · exact remove_loop hq hx hy hn he hs hp e
  · exact remove_hit hq hx hy hn he hs ht hp e

end OpenMatch
