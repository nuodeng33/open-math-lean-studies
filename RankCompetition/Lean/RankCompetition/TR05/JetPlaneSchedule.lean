module

public import RankCompetition.TR05.JetPlaneBlock

/-!
Apply each local test to its scheduled points and to the unused positions in the same plane.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

open RankCompetition.TR05.Twin (Plan)
namespace Schedule
variable (G : Coordinates A B I) (P : Plan C D J I L)

def pin (d : D) (c : C) :=
  if c = P.row (P.home d,false) then (1:ℝ)
  else if c = P.row (P.home d,true) then G.slope (P.slot d) else 0

def active (v : D → Point A B) (j : J) (i : I) :=
  if P.home (P.order j (.inl i)) = j then v (P.order j (.inl i)) else 0

theorem active_here (v : D → Point A B) (d : D) :
    active P v (P.home d) (P.slot d) = v d := by simp [active,P.here]

theorem same (j : J) (i : I) (k : Bool)
    (h : P.home (P.order j (.inl i)) = j) :
    pin G P (P.order j (.inl i)) (P.row (j,k)) = G.coeff i k := by
  cases k <;> simp [pin,h,P.assigned h,Coordinates.coeff]

theorem other {j : J} {d : D} (hne : P.home d ≠ j) (k : Bool) :
    pin G P d (P.row (j,k)) = 0 := by simp [pin,Ne.symm hne]

theorem active_gauge (v : D → Point A B) (h : ∀ d, G.pivots (P.slot d) (v d) = 0)
    (j : J) (i : I) : G.pivots i (active P v j i) = 0 := by
  unfold active
  split
  next he =>
    have hh := h (P.order j (.inl i))
    rwa [P.assigned he] at hh
  rfl

theorem agree (z v : D → Point A B) (w : D → C → ℝ)
    (j : J) (i : I) (k : Bool) (a : A) (b : B) :
    let d := P.order j (.inl i)
    let c := P.row (j,k)
    cell (z d) (v d) (pin G P d c) (w d c) a b =
      cell (z d) (active P v j i) (G.coeff i k) (w d c) a b := by
  dsimp only
  unfold active
  split
  next h => rw [same G P _ _ _ h]
  next h => simp [other G P h,cell,change]

end Schedule

end Plane

end RankCompetition.TR05.Jet
