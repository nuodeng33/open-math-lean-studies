import KSFullProbeIntersections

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

theorem start (l : KSLocus.location h) (a : KSLanding.attained u k)
    (j i : Bool) : seen s p (KSOutcome.opening h u v j i) ↔ planeMap s p ∈ surface s := by
  constructor
  · intro t
    obtain ⟨n,e⟩ := fromSource s p (root h) (KSOutcome.opening h u v j i) t
    exact ((l.1 p n).mp e).2
  intro e
  have c : KSLanding.active u p k := a.1 p
  exact fromPath s p (root h) (west h i) (center h j)
    (KSSheaf.a u i) (v.1 i) (u.1.1.1 i) (KSSheaf.b u j i)
    (v.2.1 j i) (u.1.1.2.1 j i) ((c.2.1 e).2.2 j i)

theorem middle (l : KSLocus.location h) (a : KSLanding.attained u k)
    (e : intersections s t k) (i j r : Bool) :
    seen s p (KSOutcome.crossing h u v i j r) ↔ planeMap s p ∈ surface (k i j) := by
  constructor
  · intro y
    obtain ⟨n,w⟩ := fromSource s p (west h i) (KSOutcome.crossing h u v i j r) y
    obtain ⟨m,b⟩ := toTarget s p (east h j) (KSOutcome.crossing h u v i j r) y
    exact e i j _ ((l.2.1 i p n).mp w).2 ((l.2.2.2.1 j p m).mp b).2
  intro d
  have c : KSLanding.active u p k := a.1 p
  exact fromPath s p (west h i) (center h r) (east h j)
    (KSSheaf.b u r i) (v.2.1 r i) (u.1.1.2.1 r i)
    (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j)
    (c.2.2.1 i j ((samePoint s (k i j) p).mpr d) r)

theorem finish (l : KSLocus.location h) (a : KSLanding.attained u k)
    (r j : Bool) : seen s p (KSOutcome.closing h u v r j) ↔ planeMap s p ∈ surface t := by
  constructor
  · intro y
    obtain ⟨n,e⟩ := toTarget s p (endStage h) (KSOutcome.closing h u v r j) y
    exact ((l.2.2.2.2 p n).mp e).2
  intro e
  have c : KSLanding.active u p k := a.1 p
  exact fromPath s p (center h r) (east h j) (endStage h)
    (KSSheaf.c u r j) (v.2.2.1 r j) (u.1.1.2.2.1 r j)
    (KSSheaf.d u j) (v.2.2.2 j) (u.1.1.2.2.2 j)
    ((c.2.2.2 ((samePoint s t p).mpr e)).2.2 r j)

end
end KSProbe