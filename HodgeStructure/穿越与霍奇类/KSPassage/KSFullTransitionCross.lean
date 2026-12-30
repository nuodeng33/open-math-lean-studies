import KSFullTransitionStages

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

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    {T : Lift U} {T' : Lift U'} {S : Lift W} {S' : Lift W'}

theorem across (H : (KSPlane.grid (X →ₗ[ℂ] Y)).Total)
    (e : slotAt s i=slotAt k b) (f : slotAt k (!b)=slotAt t j)
    (h : matchAll T' s k T) (g : matchAll S' k t S) (u : KSFactors.pass b T' S) :
    intertwines (incoming i T) (rebase s t (outgoing j S'))
      (fun z => KSRidge.betweenCharts s t k (KSRidge.pairHom b (T'.hom S) (move s k z) H)) :=
  ((front s k i b e h).comp
    (transport s k (KSEquiv.cross b T' S u H))).comp (returnFrom s t k j (!b) f g)

end
end KSTransition