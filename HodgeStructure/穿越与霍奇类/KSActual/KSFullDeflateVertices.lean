import KSFullDeflateTerms

namespace KSDeflate
open KSRegular KSDown KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B' : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

open KSDeck (Γ)
open KSSeed (Period)
open KSPlane (reset Lift)
open KSSingle (coords move)
open KSBlock (stage singleBar residual oneD doubleD defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (R B P C r left right last)
open KSKoszul (Box Both)
variable (s t : Fin 6) (b : Bool)

def origin :
    Retract (simple R) beginAt r (simple (Γ →₀ Both ℂ))
      (KSLevel.total (fun _ => KSSlot.paired ℂ)) (fun z => KSLane.total (doublePlain z)) :=
  summed (D:=doubleD) (E:=doublePlain) (doubles id)

def upper (M : Type) [AddCommGroup M] [Module ℂ M] :
    Retract (simple (B M)) (input M) (left M b) (simple (Period →₀ Box M))
      (KSLevel.total (fun _ => KSSlot.single M)) (fun z => KSLane.total (onePlain b M z)) :=
  summed (D:=fun z => oneD z b M) (E:=onePlain b M) (singles b M id)

def lower (M : Type) [AddCommGroup M] [Module ℂ M] :
    Retract (each Period (singleBar M)) (output M) (right s t M b) (each Period (Box M))
      (KSLevel.product (fun _ => KSSlot.single M))
      (fun z => KSLane.product (onePlain b M (move s t z))) :=
  expanded (D:=fun z => oneD (move s t z) b M)
    (E:=fun z => onePlain b M (move s t z)) (singles b M (move s t))

def endPoint :
    Retract (each Γ stage) endAt (last s t) (each Γ (Both ℂ))
      (KSLevel.product (fun _ => KSSlot.paired ℂ))
      (fun z => KSLane.product (doublePlain (move s t z))) :=
  expanded (D:=fun z => doubleD (move s t z)) (E:=fun z => doublePlain (move s t z))
    (doubles (move s t))

end
end KSDeflate