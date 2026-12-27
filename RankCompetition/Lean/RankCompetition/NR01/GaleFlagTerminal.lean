module

public import RankCompetition.NR01.GaleFlagMarkSlots
public import RankCompetition.NR01.GalePicture

/-!
# Terminal rejection for marked cycles of exact real slack matrices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {n L : ℕ} [NeZero L] {p : Pair n 9}

theorem terminal (P : Picture p) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L)
    (hn : 25 ≤ n) (π : Equiv.Perm (Fin 9)) (a : Fin L) (q : ℕ)
    (hx : ∀ i : Fin L, Bits.get 9 q (2*i.val) = Nine.supportCode π (C.X (a+i)))
    (hy : ∀ i : Fin L, Bits.get 9 q (2*i.val+1) = Nine.supportCode π (C.Y (a+i))) :
    ∀ h, witness q L h = false :=
  terminal_marks C P.cols P.rows hn π a q hx hy


end RankCompetition.NR01.Gale.Flag
