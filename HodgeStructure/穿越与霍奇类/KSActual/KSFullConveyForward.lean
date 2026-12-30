import KSFullConveyResolution

namespace KSConvey
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible ambient)
open KSPush (dual)
open KSNetwork (directRegular oppositeRegular)
open KSCarrier (Objects Relabel)
variable (L : KSSeed.LatticeMap)

def forward : Objects Ambient where
  root := vertex 4 (KSSurface.base 4) KSBundle.flat 2
  west i := vertex 4 (KSSurface.left 4 i) (KSBundle.fibre (KSPlane.incoming L (admissible 4) i)) 1
  center p := vertex 4 Set.univ (KSBundle.fibre (ambient L (admissible 4) p)) 0
  east j := vertex 4 (KSSurface.right 4 5 j)
    (KSBundle.move 4 5 (KSBundle.fibre (KSPlane.outgoing L (admissible 5) j))) 1
  finish := vertex 4 (KSSurface.last 4 5) KSBundle.flat 2

theorem forwardIso (h : KSRealize.forward L) :
    Nonempty (Relabel (stage (directRegular L)) (forward L)) := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨⟨scale a,fun i => scale (b i),fun p => scale (c p),fun j => scale (d j),scale e⟩⟩

end
end KSConvey