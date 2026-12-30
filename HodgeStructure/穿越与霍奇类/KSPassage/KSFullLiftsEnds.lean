import KSFullLiftsGates

namespace KSLifts
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSingle (coords mark move)
open KSPlane (reset Lift)
open KSUnary (Word)
open KSSeed (Period)
open KSBands (single)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
variable (s t : Fin 6) (b c : Bool)

open KSBlock (label index emits receives reduces inserts residual)

theorem startGate {u : Γ → V → Word → Box M} (h : ∀ i, single (u i)) :
    localMap (fun z => KSLane.start (label (!b)) (reduces z b (fun m => u m z))) := by
  apply start _ (F:=fun m z => reduces z b (fun k => u k z) m)
  intro m
  exact KSBands.leg (KSBands.removed b (reset m)) (h m)
    (fun z => (KSRadial.head (reset m z) b ((h m).1 z)).scales)

theorem endGate {u : Γ → V → Word → Box (M →ₗ[ℂ] ℂ)} (h : ∀ i, single (u i)) :
    Morph (each Period (KSBlock.singleBar M)) (each Γ KSBlock.stage)
      (fun z => KSLane.endAt (label b) (inserts (move s t z) b (fun m => u m (move s t z)))) := by
  apply finish _ (F:=fun m z => inserts (move s t z) b (fun k => u k (move s t z)) m)
  intro m
  exact pre (KSBands.leg (KSBands.inserted b (reset m)) (h m)
    (fun z => (KSRadial.tail (reset m z) b ((h m).1 z)).scales))
    (KSSingle.moveRegular s t)

end
end KSLifts