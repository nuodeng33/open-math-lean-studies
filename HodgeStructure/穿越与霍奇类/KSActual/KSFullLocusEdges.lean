import KSFullLocusPairs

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

open KSDeck (planeMap)
open KSDetection (west center east)
open KSNetwork (Nodes regular)
open KSDeflate (upper lower full)
open KSTranslate (Transport)
variable {L N : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup N] [Module ℂ N]
    {s t : Fin 6} {U : Nodes L M N} (n : regular s t U)

theorem atWest [Nontrivial L] [FiniteDimensional ℂ L]
    {F : Transport (Period →₀ Box L)} (b : Bool)
    (w : KSReduced.realized s (west n b) (upper b L) F) (p : V) (i : ℤ) :
    lives s (west n b) p i ↔ i=1 ∧ KSReframe.simple s b (planeMap s p) := by
  apply through s (west n b) (upper b L) w p i
  intro a
  rw [←KSUniform.onto]
  exact sumOne KSLocale.fixed b a

theorem atEast [Nontrivial N] [FiniteDimensional ℂ N]
    {F : Transport (Period → Box N)} (b : Bool)
    (w : KSReduced.realized s (east n b) (lower s t b N) F) (p : V) (i : ℤ) :
    lives s (east n b) p i ↔ i=1 ∧ KSReframe.simple t b (planeMap s p) := by
  apply through s (east n b) (lower s t b N) w p i
  intro a
  rw [←KSProjection.move s t,←KSUniform.onto]
  exact allOne (KSLocale.across s t) b a

theorem atCenter [Nontrivial M] {F : Transport M} (b : Bool)
    (w : KSReduced.realized s (center n b) (full M) F) (p : V) (i : ℤ) :
    lives s (center n b) p i ↔ i=0 :=
  through s (center n b) (full M) w p i _ constantSpace

end
end KSLocus