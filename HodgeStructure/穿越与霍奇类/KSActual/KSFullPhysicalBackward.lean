import KSFullPhysicalForward

namespace KSPhysical
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTurning (Twist)
open KSConvey (Ambient vertex scale)
open KSCarrier (Objects Arrows Relabel)
open KSRealign (stage stable bundle)
open KSPlane (admissible ambient)
open KSPush (dual)
open KSNetwork (directRegular oppositeRegular)
open KSCarrier (Objects Relabel)
variable (τ : Twist) (L : KSSeed.LatticeMap)

def backward : Objects Ambient where
  root := place τ 5 (KSSurface.base 5) KSBundle.flat 2
  west i := place τ 5 (KSSurface.left 5 i) (KSBundle.fibre (dual (KSPlane.outgoing L (admissible 5) i))) 1
  center p := place τ 5 Set.univ (KSBundle.fibre (dual (ambient L (admissible 5) p))) 0
  east j := place τ 5 (KSSurface.right 5 4 j)
    (KSBundle.move 5 4 (KSBundle.fibre (dual (KSPlane.incoming L (admissible 4) j)))) 1
  finish := place τ 5 (KSSurface.last 5 4) KSBundle.flat 2

theorem backwardIso :
    Nonempty (Relabel (KSMoved.rows τ (oppositeRegular L)) (backward τ L)) := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.second L
  exact ⟨⟨scale (first τ (oppositeRegular L) a),fun i => scale (second τ (oppositeRegular L) i (dual (KSPlane.outgoing L (admissible 5) i)) (b i)),
    fun p => scale (third τ (oppositeRegular L) p (dual (ambient L (admissible 5) p)) (c p)),
    fun j => scale (fourth τ (oppositeRegular L) j (dual (KSPlane.incoming L (admissible 4) j)) (d j)),scale (fifth τ (oppositeRegular L) e)⟩⟩

end
end KSPhysical