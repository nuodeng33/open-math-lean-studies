import KSFullLawsSource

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

variable [FiniteDimensional ℂ X] {U : KSDeck.System (X →ₗ[ℂ] ℂ)} (T : Lift U)
    {H : (grid (X →ₗ[ℂ] ℂ)).Total}

theorem finish (e : (grid (X →ₗ[ℂ] ℂ)).hom 3 H) :
    Morph (simple (P X)) (each Γ stage)
      (fun z => (KSRidge.post T (move s t z) H).comp (KSRecode.switch s t)) := by
  have a : localMap (fun _ => KSRecode.switch (A:=X) s t) :=
    fixed _ (KSWeighted.recodes s t (KSSlot.base X)).scales
  refine Morph.comp ?_ a
  apply into (F:=fun m z =>
    (KSSplice.lastMap (reset m (move s t z)) X).realizes 4 (KSBlock.data (move s t z) T H m))
  intro m
  have v := KSBands.equivalent (KSBands.last (reset m)) (KSBands.shifted T H m) 4
    (fun z => (KSRadial.homotopy (reset m z) T m (KSSlot.baseCompatible _)
      (KSRadial.terminal _) e).scales)
  exact KSRegular.pre v (KSSingle.moveRegular s t)

end
end KSLaws