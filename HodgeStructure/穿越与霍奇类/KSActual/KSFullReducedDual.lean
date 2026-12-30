import KSFullReducedForward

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

def backward :=
  realized 5 (root (oppositeRegular L)) origin (direct normals flat) ∧
  (∀ i, realized 5 (west (oppositeRegular L) i) (upper i PB)
    (direct (normal i) (box (dual (KSPlane.outgoing L (admissible 5) i))))) ∧
  (∀ p, realized 5 (center (oppositeRegular L) p) (full PM)
    (fibre (dual (ambient L (admissible 5) p)))) ∧
  (∀ j, realized 5 (east (oppositeRegular L) j) (lower 5 4 j PB)
    (rebase 5 4 (cartesian (normal j) (box (dual (KSPlane.incoming L (admissible 4) j)))))) ∧
  realized 5 (endStage (oppositeRegular L)) (endPoint 5 4)
    (rebase 5 4 (cartesian normals flat))

theorem second : backward L :=
  ⟨isomorphism _ _ _ originMap,
    fun i => isomorphism _ _ _ (upperMap i (dual (KSPlane.outgoing L (admissible 5) i))),
    fun p => isomorphism _ _ _ (fullMap (dual (ambient L (admissible 5) p))),
    fun j => isomorphism _ _ _ (lowerMap 5 4 j (dual (KSPlane.incoming L (admissible 4) j))),
    isomorphism _ _ _ (endMap 5 4)⟩

theorem all : (∀ L₀ : KSSeed.LatticeMap, forward L₀ ∧ backward L₀) ∧
    (∃ D : KSReceipt.Tables, KSOutcome.actual D) ∧
    (∀ D : KSReceipt.Tables, KSOutcome.actual D) :=
  ⟨fun L₀ => ⟨first L₀,second L₀⟩,KSOutcome.all⟩

end
end KSReduced