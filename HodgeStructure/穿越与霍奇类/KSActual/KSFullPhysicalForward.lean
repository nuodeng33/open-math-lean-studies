import KSFullPhysicalPlaces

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

def forward : Objects Ambient where
  root := place τ 4 (KSSurface.base 4) KSBundle.flat 2
  west i := place τ 4 (KSSurface.left 4 i) (KSBundle.fibre (KSPlane.incoming L (admissible 4) i)) 1
  center p := place τ 4 Set.univ (KSBundle.fibre (ambient L (admissible 4) p)) 0
  east j := place τ 4 (KSSurface.right 4 5 j)
    (KSBundle.move 4 5 (KSBundle.fibre (KSPlane.outgoing L (admissible 5) j))) 1
  finish := place τ 4 (KSSurface.last 4 5) KSBundle.flat 2

theorem forwardIso :
    Nonempty (Relabel (KSMoved.rows τ (directRegular L)) (forward τ L)) := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.first L
  exact ⟨⟨scale (first τ (directRegular L) a),fun i => scale (second τ (directRegular L) i (KSPlane.incoming L (admissible 4) i) (b i)),
    fun p => scale (third τ (directRegular L) p (ambient L (admissible 4) p) (c p)),
    fun j => scale (fourth τ (directRegular L) j (KSPlane.outgoing L (admissible 5) j) (d j)),scale (fifth τ (directRegular L) e)⟩⟩

end
end KSPhysical