import KSFullReducedCanonical

namespace KSReduced
open KSDeflate KSDown KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTranslate (direct cartesian rebase normals normal box fibre)
open KSDetection (root west center east endStage)
open KSNetwork (directRegular oppositeRegular)
open KSPlane (admissible ambient)
open KSPush (dual)
open KSDeck (PairFibre FourFibre)
open KSSpine (PB PM)
variable (L : KSSeed.LatticeMap)

def forward :=
  realized 4 (root (directRegular L)) origin (direct normals flat) ∧
  (∀ i, realized 4 (west (directRegular L) i) (upper i PairFibre)
    (direct (normal i) (box (KSPlane.incoming L (admissible 4) i)))) ∧
  (∀ p, realized 4 (center (directRegular L) p) (full FourFibre)
    (fibre (ambient L (admissible 4) p))) ∧
  (∀ j, realized 4 (east (directRegular L) j) (lower 4 5 j PairFibre)
    (rebase 4 5 (cartesian (normal j) (box (KSPlane.outgoing L (admissible 5) j))))) ∧
  realized 4 (endStage (directRegular L)) (endPoint 4 5)
    (rebase 4 5 (cartesian normals flat))

theorem first : forward L :=
  ⟨isomorphism _ _ _ originMap,
    fun i => isomorphism _ _ _ (upperMap i (KSPlane.incoming L (admissible 4) i)),
    fun p => isomorphism _ _ _ (fullMap (ambient L (admissible 4) p)),
    fun j => isomorphism _ _ _ (lowerMap 4 5 j (KSPlane.outgoing L (admissible 5) j)),
    isomorphism _ _ _ (endMap 4 5)⟩

end
end KSReduced