import KSFullRealizeForward

namespace KSRealize
open CategoryTheory HomologicalComplex KSSite KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeflate (origin endPoint upper lower full flat)
open KSTranslate (direct cartesian rebase normals normal box fibre)
open KSDetection (root west center east endStage)
open KSNetwork (regular Nodes directRegular oppositeRegular)
open KSPlane (admissible ambient)
open KSPush (dual)
open KSDeck (PairFibre FourFibre)
open KSSpine (PB PM)
open KSStratum (chartIn chartOut pairChart singleChart fullChart)
open KSLocale (across)

variable (L : KSSeed.LatticeMap)

def backward :=
  represents 5 (root (oppositeRegular L)) (KSSurface.base 5) KSBundle.flat 2 ∧
  (∀ i, represents 5 (west (oppositeRegular L) i) (KSSurface.left 5 i)
    (KSBundle.fibre (dual (KSPlane.outgoing L (admissible 5) i))) 1) ∧
  (∀ p, represents 5 (center (oppositeRegular L) p) Set.univ (KSBundle.fibre (dual (ambient L (admissible 5) p))) 0) ∧
  (∀ j, represents 5 (east (oppositeRegular L) j) (KSSurface.right 5 4 j)
    (KSBundle.move 5 4 (KSBundle.fibre (dual (KSPlane.incoming L (admissible 4) j)))) 1) ∧
  represents 5 (endStage (oppositeRegular L)) (KSSurface.last 5 4) KSBundle.flat 2

theorem backwardAll : backward L := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.second L
  exact ⟨first (oppositeRegular L) a,fun i => second (oppositeRegular L) i (dual (KSPlane.outgoing L (admissible 5) i)) (b i),
    fun p => third (oppositeRegular L) p (dual (ambient L (admissible 5) p)) (c p),
    fun j => fourth (oppositeRegular L) j (dual (KSPlane.incoming L (admissible 4) j)) (d j),fifth (oppositeRegular L) e⟩

end
end KSRealize