import KSFullDeflateVertices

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

def flat : Transport (Both ℂ) := fun _ _ => AddMonoidHom.id _

theorem originMap : intertwines source (direct normals flat) (fun _ => origin.π) :=
  summedIntertwines normals (barIntertwines flat)

theorem endMap : intertwines (rebase s t target)
    (rebase s t (cartesian normals flat)) (fun _ => (endPoint s t).π) :=
  rebaseCompatible s t (productIntertwines normals (barIntertwines flat))

variable {U : KSDeck.System M} (L : Lift U)

theorem upperMap :
    intertwines (incoming b L) (direct (normal b) (box L)) (fun _ => (upper b M).π) :=
  summedIntertwines (normal b) (barIntertwines (box L))

theorem lowerMap :
    intertwines (rebase s t (outgoing b L)) (rebase s t (cartesian (normal b) (box L)))
      (fun _ => (lower s t b M).π) :=
  rebaseCompatible s t (productIntertwines (normal b) (barIntertwines (box L)))

theorem fullMap :
    intertwines (middle L) (fibre L) (fun _ => (full M).π) :=
  barIntertwines (fibre L)

end
end KSDeflate