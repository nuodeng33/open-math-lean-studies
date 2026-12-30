import KSFullLiftsLetters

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
open KSRecode (switch)

theorem outGate {u : Γ → V → Word → Box (M →ₗ[ℂ] N)}
    (h : ∀ i, single (u i)) :
    localMap (fun z => KSLane.out (emits z b (fun m => u m z))) := by
  apply out (F:=fun j z => emits z b (fun m => u m z) j)
  intro i
  exact KSBands.leg (KSBands.entered (fun z => residual z b i))
    (h (index b i)) (fun z => (KSRadial.out _ ((h _).1 z)).scales)

theorem incoming {u : Γ → V → Word → Box (M →ₗ[ℂ] N)}
    (h : ∀ i, single (u i)) :
    Morph (simple (KSRidge.P M)) (each Period (KSBlock.singleBar N))
      (fun z => (KSLane.into (receives (move s t z) b (fun m => u m (move s t z)))).comp
        (switch s t)) := by
  have r : localMap (fun _ => switch (A:=M) s t) :=
    fixed _ (KSWeighted.recodes s t (KSSlot.base M)).scales
  refine Morph.comp ?_ r
  apply into (F:=fun j z => receives (move s t z) b (fun m => u m (move s t z)) j)
  intro i
  exact pre (KSBands.leg (KSBands.received (fun z => residual z b i))
    (h (index b i)) (fun z => (KSRadial.into _ ((h _).1 z)).scales))
    (KSSingle.moveRegular s t)

end
end KSLifts