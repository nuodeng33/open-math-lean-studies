import KSFullMovedRows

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

theorem squares (a : KSNetwork.products s t L N) : KSCarrier.paired (chain τ h u v) := by
  refine ⟨?_,?_,?_⟩
  · intro r
    exact KSPorted.same τ (KSRealign.finite _) (KSRealign.finite _) (KSRealign.finite _) s
      (root h) (west h false) (center h r)
      (KSSheaf.a u false) (v.1 false) (u.1.1.1 false)
      (KSSheaf.b u r false) (v.2.1 r false) (u.1.1.2.1 r false)
      (KSRealign.finite _) (west h true)
      (KSSheaf.a u true) (v.1 true) (u.1.1.1 true)
      (KSSheaf.b u r true) (v.2.1 r true) (u.1.1.2.1 r true) (a.1 r)
  · intro i j
    exact KSPorted.same τ (KSRealign.finite _) (KSRealign.finite _) (KSRealign.product _ _) s
      (west h i) (center h false) (east h j)
      (KSSheaf.b u false i) (v.2.1 false i) (u.1.1.2.1 false i)
      (KSSheaf.c u false j) (v.2.2.1 false j) (u.1.1.2.2.1 false j)
      (KSRealign.finite _) (center h true)
      (KSSheaf.b u true i) (v.2.1 true i) (u.1.1.2.1 true i)
      (KSSheaf.c u true j) (v.2.2.1 true j) (u.1.1.2.2.1 true j) (a.2.1 i j)
  intro r
  exact KSPorted.same τ (KSRealign.finite _) (KSRealign.product _ _) (KSRealign.product _ _) s
      (center h r) (east h false) (endStage h)
      (KSSheaf.c u r false) (v.2.2.1 r false) (u.1.1.2.2.1 r false)
      (KSSheaf.d u false) (v.2.2.2 false) (u.1.1.2.2.2 false)
    (KSRealign.product _ _) (east h true)
      (KSSheaf.c u r true) (v.2.2.1 r true) (u.1.1.2.2.1 r true)
      (KSSheaf.d u true) (v.2.2.2 true) (u.1.1.2.2.2 true) (a.2.2 r)

end
end KSMoved