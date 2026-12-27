module

public import RankCompetition.NR01.GaleFlagPartner

/-!
# The alternating cyclic order of the two support families
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

abbrev Seats (V : Submodule ℝ E) (u b : E) := Points (tangent V u) b

/-- Rows follow their first incident column around the cycle. -/
structure Cycle (V W : Submodule ℝ E) (u v b c : E) (L : ℕ) [NeZero L] where
  X : Fin L → Seats V u b
  Y : Fin L → Seats W v c
  injX : Function.Injective X
  injY : Function.Injective Y
  coverX : ∀ x : Seats V u b, ∀ y : Seats W v c,
    Disjoint (support x.val) (support y.val) → ∃ i, X i = x
  coverY : ∀ x : Seats V u b, ∀ y : Seats W v c,
    Disjoint (support x.val) (support y.val) → ∃ j, Y j = y
  touch : ∀ i j, Disjoint (support (X i).val) (support (Y j).val) ↔ i = j ∨ i = j+1
  strict : ∀ a b c d : Fin L, 0 < (b-a).val → (b-a).val ≤ (c-a).val →
    (c-a).val < (d-a).val →
    weight (X a).val (Y d).val * weight (X b).val (Y c).val <
      weight (X a).val (Y c).val * weight (X b).val (Y d).val

namespace Cycle

variable {L : ℕ} [NeZero L] (C : Cycle V W u v b c L)

theorem zeros (i j : Fin L) : weight (C.X i).val (C.Y j).val = 0 ↔ i = j ∨ i = j+1 := by
  rw [weight_zero_iff (C.X i).property.1.2 (C.Y j).property.1.2,C.touch]

end Cycle


end RankCompetition.NR01.Gale.Flag
