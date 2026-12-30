import KSFullTransitionMiddle

namespace KSTransition
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift Δ)
open KSSingle (transfer move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSheet (matchAll)
open KSArrow (slotAt)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {U U' : KSDeck.System X} {W W' : KSDeck.System Y}
    (s t k : Fin 6) (i j b : Bool)

variable {T : Lift U} {T' : Lift U'}

theorem alignment (e : slotAt s i=slotAt t j) (a : Δ) :
    normal j (transfer s t a) = normal i a :=
  KSRecode.project s t i j e a

theorem front (e : slotAt s i=slotAt t j) (h : matchAll T' s t T) :
    intertwines (incoming i T) (rebase s t (incoming j T')) (fun _ => summed s t Period) := by
  intro a z x
  have u : (rebase s t (incoming j T') a z).comp (summed s t Period) =
      (summed s t Period).comp (incoming i T a z) := by
    apply Finsupp.addHom_ext
    intro d v
    rw [AddMonoidHom.comp_apply,summed,KSLane.totalAt,rebase,incoming,mapIn,
      AddMonoidHom.comp_apply,incoming,mapIn,KSLane.totalAt,alignment s t i j e,
      singleAt s t h]
  exact DFunLike.congr_fun u x

theorem rear (e : slotAt s i=slotAt t j) (h : matchAll T' s t T) :
    intertwines (outgoing i T) (rebase s t (outgoing j T')) (fun _ => expanded s t Period) := by
  intro a z x
  apply KSTranslate.ext (normal i) a
  intro d
  simp only [expanded,outgoing,rebase,KSLane.productAt]
  rw [mapOut,←alignment s t i j e,mapOut,KSLane.productAt,singleAt s t h]

theorem returnFrom (e : slotAt k b=slotAt t j) (h : matchAll T' k t T) :
    intertwines (rebase s k (outgoing b T)) (rebase s t (outgoing j T'))
      (fun _ => expanded k t Period) :=
  returnAt s t k (rear k t b j e h)

end
end KSTransition