import KSFullNetworkWitness

namespace KSNetwork
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (Model simple each)
open KSChannel (beginAt endAt input mid output)
open KSBlock (singleBar stage defaultD)
open KSRidge (R B P C Diagram r left right last)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

open KSPlane (Lift grid)
open KSSheet (matchAll)
variable (k : Fin 6) (b i j p : Bool) (L : Diagram X Y Z)

variable [FiniteDimensional ℂ Y] {U U' : KSDeck.System Y}
    (T : Lift U) (T' : Lift U')

omit [Module ℂ X] [Module ℂ Z] in
theorem opening {f g : (grid Y).Total} (h : KSRidge.begins s L p T f g)
    (w : KSFactors.launch T) :
    pair (simple R) (simple (P Y)) beginAt (mid Y) r (fun _ => defaultD Y)
      source (middle T) (L.start p false) (L.start p true) :=
  choose (U:=U) (P:=f) (Q:=g) (K:=KSPorts.onSupport s) h (KSFlow.preLegal T)
    (fun _ => KSLaws.head T) (KSEquiv.head T w)

omit [Module ℂ X] [Module ℂ Z] in
theorem closing {f g : (grid (Y →ₗ[ℂ] ℂ)).Total}
    (h : KSRidge.ends s t L p (KSPush.dual T') f g)
    (m : matchAll T' s t T) (w : KSFactors.arrive T') :
    pair (simple (P Y)) (each Γ stage) (mid Y) endAt (fun _ => defaultD Y) (last s t)
      (middle T) (rebase s t target) (L.close p false) (L.close p true) :=
  choose (U:=KSTurn.dual U') (P:=f) (Q:=g) (K:=KSRidge.here s t)
    h (KSFlow.postLegal s t (KSPush.dual T')) (fun _ => KSLaws.finish s t (KSPush.dual T'))
    (fun H => KSTransition.last s t H m w)

end
end KSNetwork