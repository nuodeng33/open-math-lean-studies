import KSFullPreciseOutside

namespace KSPrecise
open CategoryTheory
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

open KSProbe (seen)
open scoped KSProbe KSSite

def exactArrows (s t : Fin 6) {U : Objects Ambient} (x : Arrows U) :=
  (∀ p i, seen s p (x.α i) ↔ planeMap s p ∈ surface s) ∧
  (∀ p r i, seen s p (x.β r i) ↔ simple s i (planeMap s p)) ∧
  (∀ p r j, seen s p (x.γ r j) ↔ simple t j (planeMap s p)) ∧
  ∀ p j, seen s p (x.δ j) ↔ planeMap s p ∈ surface t

theorem onGraph (l : KSLocus.location h) (a : KSLanding.attained u k)
    (c : KSLeading.inside s t L) {U : Objects Ambient} (r : Relabel (stage h) U) :
    exactArrows s t (carry r (family h u v)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p i
    exact (KSProbe.along s p _ _ _).trans (startArrow h u v k p l a i)
  · intro p b i
    exact (KSProbe.along s p _ _ _).trans (westArrow h u v p l c b i)
  · intro p b j
    exact (KSProbe.along s p _ _ _).trans (eastArrow h u v p l c b j)
  intro p j
  exact (KSProbe.along s p _ _ _).trans (endArrow h u v k p l a j)

end
end KSPrecise