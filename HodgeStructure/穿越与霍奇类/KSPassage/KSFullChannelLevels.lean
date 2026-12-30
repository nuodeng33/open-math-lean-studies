import KSFullRadialHomotopy

namespace KSChannel
open KSWeighted KSSlot KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLevel (Hom Weight)
open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (move coords)
open KSPlane (reset)
open KSBlock (label oneD doubleD defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6) (b : Bool) (z : V)

def beginAt : Weight R := KSLevel.total (fun _ => group (paired ℂ))
def endAt : Weight R' := KSLevel.product (fun _ => group (paired ℂ))
def input (X : Type) [AddCommGroup X] [Module ℂ X] : Weight (B X) :=
  KSLevel.total (fun _ => group (single X))
def mid (X : Type) [AddCommGroup X] [Module ℂ X] : Weight (P X) := group (base X)
def output (X : Type) [AddCommGroup X] [Module ℂ X] : Weight (C X) :=
  KSLevel.product (fun _ => group (single X))

theorem source : KSLevel.Complex beginAt (r z) :=
  KSLevel.Complex.total (fun _ => (KSSlot.double _ _).resolution)

theorem target : KSLevel.Complex endAt (last s t z) :=
  KSLevel.Complex.product (fun _ => (KSSlot.double _ _).resolution)

theorem enters : KSLevel.Complex (input X) (left X b z) :=
  KSLevel.Complex.total (fun _ => (KSSlot.simple _).resolution)

theorem leaves : KSLevel.Complex (output X) (right s t X b z) :=
  KSLevel.Complex.product (fun _ => (KSSlot.simple _).resolution)

theorem center : KSLevel.Complex (mid X) (defaultD X) :=
  (KSSlot.baseCompatible X).resolution

theorem summed :
    Hom (input X) (input X) 0 (KSRecode.summed s t Period) :=
  KSLevel.direct (fun _ => recodes s t _)

theorem expanded :
    Hom (output X) (output X) 0 (KSRecode.expanded s t Period) :=
  KSLevel.cartesian (fun _ => recodes s t _)

end
end KSChannel