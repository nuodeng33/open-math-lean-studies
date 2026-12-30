import KSFullCarrierTransport

namespace KSConvey
open CategoryTheory KSSite KSDetection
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

abbrev Ambient := DerivedCategory Sheaves

def stage : Objects Ambient where
  root := Q.obj (object s (root h))
  west i := Q.obj (object s (west h i))
  center p := Q.obj (object s (center h p))
  east j := Q.obj (object s (east h j))
  finish := Q.obj (object s (endStage h))

def family : Arrows (stage h) where
  α := KSOutcome.α h u v
  β := KSOutcome.β h u v
  γ := KSOutcome.γ h u v
  δ := KSOutcome.δ h u v

theorem raw (m : KSOutcome.verified h u v) : KSCarrier.verified (family h u v) := m

theorem transport (U : Objects Ambient) (m : KSOutcome.verified h u v)
    (w : Nonempty (Relabel (stage h) U)) :
    ∃ r : Relabel (stage h) U, KSCarrier.verified (KSCarrier.carry r (family h u v)) :=
  w.elim fun r => ⟨r,KSCarrier.transfer _ _ (raw h u v m)⟩

end
end KSConvey