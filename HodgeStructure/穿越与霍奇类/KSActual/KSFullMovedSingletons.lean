import KSFullMovedFootprint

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

def singleAt (τ : KSTurning.Twist) (s t : Fin 6)
    {U : Objects Ambient} (x : Arrows U) :=
  (∀ p i, KSDeck.planeMap s (τ.axis.f p) ∈ surface s → seen s p (x.α i)) ∧
  (∀ p r i, simple s i (KSDeck.planeMap s (τ.axis.f p)) → seen s p (x.β r i)) ∧
  (∀ p r j, simple t j (KSDeck.planeMap s (τ.axis.f p)) → seen s p (x.γ r j)) ∧
  ∀ p j, KSDeck.planeMap s (τ.axis.f p) ∈ surface t → seen s p (x.δ j)

theorem singles (k : Bool → Bool → Fin 6) (a : along τ s t k (chain τ h u v))
    (c : KSLeading.inside s t L) : singleAt τ s t (chain τ h u v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p i y
    exact (KSPrecise.factors s p ((chain τ h u v).α i) ((chain τ h u v).β false i)
      (a.1 p false i y)).1
  · intro p r i y
    exact KSPorted.one τ (KSRealign.finite _) s (west h i) (center h r)
      (KSSheaf.b u r i) (v.2.1 r i) (u.1.1.2.1 r i)
        p (KSBlade.left X) (c.1 r i _ y)
  · intro p r j y
    exact KSPorted.one τ (KSRealign.product _ _) s (center h r) (east h j)
      (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j)
        p (KSBlade.center Y) (c.2 r j _ y)
  intro p j y
  exact (KSPrecise.factors s p ((chain τ h u v).γ false j) ((chain τ h u v).δ j)
    (a.2.2 p false j y)).2

end
end KSMoved