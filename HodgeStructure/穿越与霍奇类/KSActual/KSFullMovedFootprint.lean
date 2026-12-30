import KSFullMovedAgreement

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
open KSDeck (surface)
open KSReframe (simple)
open KSRidge (here)
open KSCarrier (opening crossing closing)

def along (τ : KSTurning.Twist) (s t : Fin 6) (k : Bool → Bool → Fin 6)
    {U : Objects Ambient} (x : Arrows U) :=
  (∀ p r i, KSDeck.planeMap s (τ.axis.f p) ∈ surface s → seen s p (opening x r i)) ∧
  (∀ p i j r, KSDeck.planeMap s (τ.axis.f p) ∈ surface (k i j) → seen s p (crossing x i j r)) ∧
  (∀ p r j, KSDeck.planeMap s (τ.axis.f p) ∈ surface t → seen s p (closing x r j))

theorem footprint (k : Bool → Bool → Fin 6) (q : KSVisible.allProducts s t L k) :
    along τ s t k (chain τ h u v) := by
  refine ⟨?_,?_,?_⟩
  · intro p r i y
    exact KSPorted.two τ (KSRealign.finite _) (KSRealign.finite _) s
      (root h) (west h i) (center h r)
      (KSSheaf.a u i) (v.1 i) (u.1.1.1 i)
      (KSSheaf.b u r i) (v.2.1 r i) (u.1.1.2.1 r i)
        p KSBlade.root (q.1 r i _ y)
  · intro p i j r y
    exact KSPorted.two τ (KSRealign.finite _) (KSRealign.product _ _) s
      (west h i) (center h r) (east h j)
      (KSSheaf.b u r i) (v.2.1 r i) (u.1.1.2.1 r i)
      (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j)
        p (KSBlade.left X) (q.2.1 i j r _ ((KSProbe.samePoint _ _ _).mpr y))
  intro p r j y
  exact KSPorted.two τ (KSRealign.product _ _) (KSRealign.product _ _) s
    (center h r) (east h j) (endStage h)
    (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j)
    (KSSheaf.d u j) (v.2.2.2 j) (u.1.1.2.2.2 j)
    p (KSBlade.center Y) (q.2.2 r j _ ((KSProbe.samePoint _ _ _).mpr y))

end
end KSMoved