import KSFullPreciseInside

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

theorem startArrow (l : KSLocus.location h) (a : KSLanding.attained u k) (i : Bool) :
    seen s p (KSOutcome.α h u v i) ↔ planeMap s p ∈ surface s := by
  constructor
  · intro y
    obtain ⟨n,e⟩ := KSProbe.fromSource s p (root h) (KSOutcome.α h u v i) y
    exact ((l.1 p n).mp e).2
  intro e
  exact (factors s p (KSOutcome.α h u v i) (KSOutcome.β h u v false i)
    ((KSProbe.start h u v k p l a false i).mpr e)).1

theorem endArrow (l : KSLocus.location h) (a : KSLanding.attained u k) (j : Bool) :
    seen s p (KSOutcome.δ h u v j) ↔ planeMap s p ∈ surface t := by
  constructor
  · intro y
    obtain ⟨n,e⟩ := KSProbe.toTarget s p (endStage h) (KSOutcome.δ h u v j) y
    exact ((l.2.2.2.2 p n).mp e).2
  intro e
  exact (factors s p (KSOutcome.γ h u v false j) (KSOutcome.δ h u v j)
    ((KSProbe.finish h u v k p l a false j).mpr e)).2

end
end KSPrecise