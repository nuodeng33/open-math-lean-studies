import KSFullDeflateShift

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

def doublePlain (z : V) (m : Γ) :=
  (KSShift.two ℂ (coords false (reset m z)) (coords true (reset m z))).d

def onePlain (M : Type) [AddCommGroup M] [Module ℂ M] (z : V) (m : Period) :=
  (KSShift.one M (residual z b m)).d

def doubles (f : V → V) (m : Γ) :
    Retract (simple stage) (KSWeighted.group (KSSlot.paired ℂ))
      (fun z => doubleD (f z) m) (simple (Both ℂ)) (KSSlot.paired ℂ)
      (fun z => doublePlain (f z) m) :=
  bar (KSSlot.paired ℂ) (fun z => KSShift.two ℂ (coords false (reset m (f z)))
      (coords true (reset m (f z)))) (fun _ => KSSlot.double _ _)
      (fun _ => KSBands.pairParity _ _ _ _)

def singles (M : Type) [AddCommGroup M] [Module ℂ M] (f : V → V) (m : Period) :
    Retract (simple (singleBar M)) (KSWeighted.group (KSSlot.single M))
      (fun z => oneD (f z) b M m) (simple (Box M)) (KSSlot.single M)
      (fun z => onePlain b M (f z) m) :=
  bar (KSSlot.single M) (fun z => KSShift.one M (residual (f z) b m))
    (fun _ => KSSlot.simple _) (fun _ => KSLocals.oneParity M _ _)

def full (M : Type) [AddCommGroup M] [Module ℂ M] :
    Retract (simple (P M)) (mid M) (fun _ => defaultD M)
      (simple M) (KSSlot.base M) (fun _ => 0) :=
  bar (KSSlot.base M) (fun _ => KSShift.plain M) (fun _ => KSSlot.baseCompatible M)
    (fun _ => rfl)

end
end KSDeflate