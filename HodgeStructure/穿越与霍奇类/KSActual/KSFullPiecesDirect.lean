import KSFullPiecesBounds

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

theorem leftFirst :
    Pieces ((pull b 4 L).axis.f ⁻¹' KSSurface.base 4) (physical 4 b 6) := by
  apply pullback b 4 L _ (KSPresent.start 4)
  intro z y w
  change planeMap 4 z ∈ KSDeck.surface 4 ↔ _
  rw [w]
  exact KSIncidence.first b y

theorem leftLast :
    Pieces ((pull b 4 L).axis.f ⁻¹' KSSurface.last 4 5) (physical 4 b 7) := by
  apply pullback b 4 L _ (KSPresent.finish 4 5)
  intro z y w
  change planeMap 4 z ∈ KSDeck.surface 5 ↔ _
  rw [w]
  exact KSIncidence.last b y

theorem leftWest (i : Bool) :
    Pieces ((pull b 4 L).axis.f ⁻¹' KSSurface.left 4 i)
      (physical 4 b (if i then 5 else 2)) := by
  apply pullback b 4 L _ (KSPresent.west 4 i)
  intro z y w
  change KSReframe.simple 4 i (planeMap 4 z) ↔ _
  rw [w]
  exact KSIncidence.west b y i

theorem leftEast (j : Bool) :
    Pieces ((pull b 4 L).axis.f ⁻¹' KSSurface.right 4 5 j)
      (physical 4 b (if j then 4 else 3)) := by
  apply pullback b 4 L _ (KSPresent.east 4 5 j)
  intro z y w
  change KSReframe.simple 5 j (planeMap 4 z) ↔ _
  rw [w]
  exact KSIncidence.east b y j

end
end KSPieces