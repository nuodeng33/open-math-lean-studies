import KSFullProbeCriteria

namespace KSProbe
open CategoryTheory CategoryTheory.Limits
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
    (h : regular s t N) (u : KSSheaf.diagram s t L) (v : compatible s t N L)

open KSDeck (planeMap surface)
open KSReframe (simple)
open KSCarrier (Objects Arrows Relabel opening crossing closing carry)
open KSConvey (Ambient stage family)
open KSSite (object)
open KSDetection (root west center east endStage)
open KSRidge (here)
variable (k : Bool → Bool → Fin 6) (p : V)

def exactSupports (s t : Fin 6) (k : Bool → Bool → Fin 6)
    {U : Objects Ambient} (x : Arrows U) :=
  (∀ p r i, seen s p (opening x r i) ↔ planeMap s p ∈ surface s) ∧
  (∀ p i j r, seen s p (crossing x i j r) ↔ planeMap s p ∈ surface (k i j)) ∧
  (∀ p r j, seen s p (closing x r j) ↔ planeMap s p ∈ surface t)

theorem onGraph (l : KSLocus.location h) (a : KSLanding.attained u k)
    (e : intersections s t k) {U : Objects Ambient} (r : Relabel (stage h) U) :
    exactSupports s t k (carry r (family h u v)) := by
  refine ⟨?_,?_,?_⟩
  · intro p b i
    rw [KSCarrier.first,along]
    exact start h u v k p l a b i
  · intro p i j b
    rw [KSCarrier.middle,along]
    exact middle h u v k p l a e i j b
  intro p b j
  rw [KSCarrier.last,along]
  exact finish h u v k p l a b j

end
end KSProbe