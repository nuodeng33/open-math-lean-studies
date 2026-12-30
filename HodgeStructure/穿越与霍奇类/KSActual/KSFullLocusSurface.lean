import KSFullLocusReplace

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

open KSDetection (root west center east endStage)
open KSNetwork (Nodes regular)
variable {L N : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup N] [Module ℂ N]
    {s t : Fin 6} {U : Nodes L M N}

def location (n : regular s t U) :=
  (∀ p i, lives s (root n) p i ↔ i=2 ∧ KSDeck.planeMap s p ∈ KSDeck.surface s) ∧
  (∀ b p i, lives s (west n b) p i ↔ i=1 ∧ KSReframe.simple s b (KSDeck.planeMap s p)) ∧
  (∀ l p i, lives s (center n l) p i ↔ i=0) ∧
  (∀ b p i, lives s (east n b) p i ↔ i=1 ∧ KSReframe.simple t b (KSDeck.planeMap s p)) ∧
    ∀ p i, lives s (endStage n) p i ↔ i=2 ∧ KSDeck.planeMap s p ∈ KSDeck.surface t

end
end KSLocus