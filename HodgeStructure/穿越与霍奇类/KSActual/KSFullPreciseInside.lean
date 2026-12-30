import KSFullPreciseFactors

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

theorem westArrow (a : KSLocus.location h) (c : KSLeading.inside s t L) (r i : Bool) :
    seen s p (KSOutcome.β h u v r i) ↔ simple s i (planeMap s p) := by
  constructor
  · intro y
    obtain ⟨n,e⟩ := KSProbe.fromSource s p (west h i) (KSOutcome.β h u v r i) y
    exact ((a.2.1 i p n).mp e).2
  intro e
  exact single s p (west h i) (center h r)
    (KSSheaf.b u r i) (v.2.1 r i) (u.1.1.2.1 r i) (KSBlade.left X) (c.1 r i p e)

theorem eastArrow (a : KSLocus.location h) (c : KSLeading.inside s t L) (r j : Bool) :
    seen s p (KSOutcome.γ h u v r j) ↔ simple t j (planeMap s p) := by
  constructor
  · intro y
    obtain ⟨n,e⟩ := KSProbe.toTarget s p (east h j) (KSOutcome.γ h u v r j) y
    exact ((a.2.2.2.1 j p n).mp e).2
  intro e
  exact single s p (center h r) (east h j)
    (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j) (KSBlade.center Y) (c.2 r j p e)

end
end KSPrecise