import KSFullActiveChartTransport

namespace KSActiveChart
open CategoryTheory KSRegular KSRealign KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSLevel (Weight)
open KSKoszul (Box Both)
open KSUniform (labels both)
open KSDeflate (onePlain doublePlain)
open KSSingle (move moveRegular)
open scoped KSSite KSProbe
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N} {F : KSTranslate.Transport M}
    {p : V} {P : Object p}

/-- The differential of each positive-length chart is the actual Koszul differential
of one or both residual pairs in a biholomorphic coordinate system on the cover. -/
inductive Chart (P : Object p) : ℤ → Prop
  | center (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (size : Module.finrank ℂ M=16)
      (data : records P (simple M) (KSSlot.base M) (fun _ => 0)) :
      Chart P 0
  | single (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (size : Module.finrank ℂ M=4)
      (q : KSLocale.Axes) (b : Bool) (m : Period) (h : m ∈ labels (q.f p) b)
      (data : records P (simple (Box M)) (KSSlot.single M) (fun z => onePlain b M (q.f z) m)) :
      Chart P 1
  | pair (q : KSLocale.Axes) (m : Γ) (h : m ∈ both (q.f p))
      (data : records P (simple (Both ℂ)) (KSSlot.paired ℂ) (fun z => doublePlain (q.f z) m)) :
      Chart P 2

open KSCocycleRows (Row)
def atRow (k : Fin 6) (p : V) (X : Row) (n : ℤ) : Prop :=
  Chart ((KSConductor.mapped k p).obj X) n

end
end KSActiveChart