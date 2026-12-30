import KSFullRealizeCanonical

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

def forward :=
  represents 4 (root (directRegular L)) (KSSurface.base 4) KSBundle.flat 2 ∧
  (∀ i, represents 4 (west (directRegular L) i) (KSSurface.left 4 i)
    (KSBundle.fibre (KSPlane.incoming L (admissible 4) i)) 1) ∧
  (∀ p, represents 4 (center (directRegular L) p) Set.univ (KSBundle.fibre (ambient L (admissible 4) p)) 0) ∧
  (∀ j, represents 4 (east (directRegular L) j) (KSSurface.right 4 5 j)
    (KSBundle.move 4 5 (KSBundle.fibre (KSPlane.outgoing L (admissible 5) j))) 1) ∧
  represents 4 (endStage (directRegular L)) (KSSurface.last 4 5) KSBundle.flat 2

theorem forwardAll : forward L := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.first L
  exact ⟨first (directRegular L) a,fun i => second (directRegular L) i (KSPlane.incoming L (admissible 4) i) (b i),
    fun p => third (directRegular L) p (ambient L (admissible 4) p) (c p),
    fun j => fourth (directRegular L) j (KSPlane.outgoing L (admissible 5) j) (d j),fifth (directRegular L) e⟩

end
end KSRealize