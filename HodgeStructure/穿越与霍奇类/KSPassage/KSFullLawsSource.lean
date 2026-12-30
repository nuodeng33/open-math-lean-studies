import KSFullLocalsAll

namespace KSLaws
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (stage singleBar)
open KSSingle (move)
open KSPlane (Lift grid reset)
open KSRecode (summed expanded)
open KSRidge (B P C)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t k : Fin 6) (b : Bool)

variable [FiniteDimensional ℂ X] {U : KSDeck.System X} (T : Lift U) {H : (grid X).Total}

theorem head (e : (grid X).hom 3 H) :
    localMap (fun z => KSRidge.pre T z H) := by
  apply out (F:=fun m z => (KSSplice.firstMap (reset m z) X).realizes 4 (KSBlock.data z T H m))
  intro m
  exact KSBands.equivalent (KSBands.first (reset m)) (KSBands.shifted T H m) 4
    (fun z => (KSRadial.homotopy (reset m z) T m (KSSlot.double _ _)
      (KSRadial.initial _) e).scales)

end
end KSLaws