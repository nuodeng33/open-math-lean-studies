import KSFullLocusSurface

namespace KSLocus
open Filter Topology KSLocale KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (onSheet labels both)
variable {J M : Type} [AddCommGroup M] [Module ℂ M]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {p : V} {i : ℤ}

open KSDeck (surface planeMap)
open KSDetection (root west center east endStage)
open KSNetwork (Nodes regular)
open KSDeflate (origin endPoint)
variable {L N : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup N] [Module ℂ N]
    {s t : Fin 6} {U : Nodes L M N} (n : regular s t U)
    {F : KSTranslate.Transport (Γ →₀ Both ℂ)}
    {G' : KSTranslate.Transport (Γ → Both ℂ)}

theorem basePoint (w : KSReduced.realized s (root n) origin F) (p : V) (i : ℤ) :
    lives s (root n) p i ↔ i=2 ∧ planeMap s p ∈ surface s := by
  apply through s (root n) origin w p i
  intro a
  rw [←KSUniform.joint]
  exact sumBoth KSLocale.fixed a

theorem oppositePoint (w : KSReduced.realized s (endStage n) (endPoint s t) G')
    (p : V) (i : ℤ) :
    lives s (endStage n) p i ↔ i=2 ∧ planeMap s p ∈ surface t := by
  apply through s (endStage n) (endPoint s t) w p i
  intro a
  rw [←KSProjection.move s t,←KSUniform.joint]
  exact allBoth (KSLocale.across s t) a

end
end KSLocus