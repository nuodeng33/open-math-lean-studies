import KSFullPiecesDirect

namespace KSPieces
open Filter Topology KSProjection KSTag KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSOuter.Atlas (levelSet)
open KSPresent (staysOut)
open scoped Classical
variable {I : Type} {H : Set V} {C : I → Set V} {k : Fin 6} {p : V}

open KSTurning (pull)
variable (b : Bool) (L : Atlas.Multiplier KSSeed.Four)

theorem rightFirst :
    Pieces ((pull b 5 L).axis.f ⁻¹' KSSurface.base 5) (physical 5 b 7) := by
  apply pullback b 5 L _ (KSPresent.start 5)
  intro z y w
  change planeMap 5 z ∈ KSDeck.surface 5 ↔ _
  rw [w]
  exact KSIncidence.last b y

theorem rightLast :
    Pieces ((pull b 5 L).axis.f ⁻¹' KSSurface.last 5 4) (physical 5 b 6) := by
  apply pullback b 5 L _ (KSPresent.finish 5 4)
  intro z y w
  change planeMap 5 z ∈ KSDeck.surface 4 ↔ _
  rw [w]
  exact KSIncidence.first b y

theorem rightWest (i : Bool) :
    Pieces ((pull b 5 L).axis.f ⁻¹' KSSurface.left 5 i)
      (physical 5 b (if i then 4 else 3)) := by
  apply pullback b 5 L _ (KSPresent.west 5 i)
  intro z y w
  change KSReframe.simple 5 i (planeMap 5 z) ↔ _
  rw [w]
  exact KSIncidence.east b y i

theorem rightEast (j : Bool) :
    Pieces ((pull b 5 L).axis.f ⁻¹' KSSurface.right 5 4 j)
      (physical 5 b (if j then 5 else 2)) := by
  apply pullback b 5 L _ (KSPresent.east 5 4 j)
  intro z y w
  change KSReframe.simple 4 j (planeMap 5 z) ↔ _
  rw [w]
  exact KSIncidence.west b y j

end
end KSPieces