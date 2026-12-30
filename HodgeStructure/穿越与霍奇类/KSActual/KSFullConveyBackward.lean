import KSFullConveyForward

namespace KSConvey
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible ambient)
open KSPush (dual)
open KSNetwork (directRegular oppositeRegular)
open KSCarrier (Objects Relabel)
variable (L : KSSeed.LatticeMap)

def backward : Objects Ambient where
  root := vertex 5 (KSSurface.base 5) KSBundle.flat 2
  west i := vertex 5 (KSSurface.left 5 i) (KSBundle.fibre (dual (KSPlane.outgoing L (admissible 5) i))) 1
  center p := vertex 5 Set.univ (KSBundle.fibre (dual (ambient L (admissible 5) p))) 0
  east j := vertex 5 (KSSurface.right 5 4 j)
    (KSBundle.move 5 4 (KSBundle.fibre (dual (KSPlane.incoming L (admissible 4) j)))) 1
  finish := vertex 5 (KSSurface.last 5 4) KSBundle.flat 2

theorem backwardIso (h : KSRealize.backward L) :
    Nonempty (Relabel (stage (oppositeRegular L)) (backward L)) := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨⟨scale a,fun i => scale (b i),fun p => scale (c p),fun j => scale (d j),scale e⟩⟩

end
end KSConvey