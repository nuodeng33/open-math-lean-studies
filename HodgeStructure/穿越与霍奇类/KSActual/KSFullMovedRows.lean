import KSFullPortedStalk

namespace KSMoved
open CategoryTheory KSSite KSDetection KSRealign
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRidge (Diagram)
open KSNetwork (Nodes regular compatible)
open KSCarrier (Objects Arrows Relabel)
open DerivedCategory (Q)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}
    (τ : KSTurning.Twist) (h : regular s t N) (u : KSSheaf.diagram s t L) (v : compatible s t N L)

open KSCarrier (opening crossing closing)
open KSConvey (Ambient)
open KSRealign (finite product)
open KSProbe (seen)
open scoped KSProbe

def rows : Objects Ambient where
  root := Q.obj (object s (stage τ (KSRealign.finite _) (root h)))
  west i := Q.obj (object s (stage τ (KSRealign.finite _) (west h i)))
  center r := Q.obj (object s (stage τ (KSRealign.finite _) (center h r)))
  east j := Q.obj (object s (stage τ (KSRealign.product _ _) (east h j)))
  finish := Q.obj (object s (stage τ (KSRealign.product _ _) (endStage h)))

def chain : Arrows (rows τ h) where
  α i := KSPorted.edge τ (KSRealign.finite _) (KSRealign.finite _) s (root h) (west h i)
    (KSSheaf.a u i) (v.1 i) (u.1.1.1 i)
  β r i := KSPorted.edge τ (KSRealign.finite _) (KSRealign.finite _) s (west h i) (center h r)
    (KSSheaf.b u r i) (v.2.1 r i) (u.1.1.2.1 r i)
  γ r j := KSPorted.edge τ (KSRealign.finite _) (KSRealign.product _ _) s (center h r) (east h j)
    (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j)
  δ j := KSPorted.edge τ (KSRealign.product _ _) (KSRealign.product _ _) s (east h j) (endStage h)
    (KSSheaf.d u j) (v.2.2.2 j) (u.1.1.2.2.2 j)

end
end KSMoved