import SixthBranchPencil
import FirstPoleGerm
import FirstPoleUnit

/-! The branch calculation in the original first pencil. The input
table checks are on the two finite coefficient jets, before any series
lifts or valuation choices. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare StagesB
open MF25.ReflectionSixthPacket
open MF25.ReflectionSixthPacket.Lift.Poly.Weighted
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

attribute [local instance] SeriesContext.coeffField SeriesContext.overField
  SeriesContext.rational SeriesContext.coeffZero SeriesContext.overZero
  SeriesContext.closed SeriesContext.alg

namespace SeriesContext
variable (s : SeriesContext)

abbrev LocalChecks :=
  InitialJets (MF25.ReflectionSixthPacket.Labels.ratios (coeffs s.k))
    (MF25.ReflectionSixthPacket.Labels.six
      (MF25.ReflectionSixthPacket.Labels.ratios (coeffs s.k)))

theorem packet_at (h : s.LocalChecks) (V : ValuationSubring s.E)
    (bound : ∀ z : PowerSeries s.k, V.valuation (s.ι z) ≤ 1)
    (small : ∀ z : PowerSeries s.k, V.valuation (s.ι z) < 1 ↔ PowerSeries.constantCoeff z = 0) :
    let := (seriesField s.ι s.inj).toAlgebra
    Nat.card (NormalizedPacket V.valuation)=36 := by
  let := (seriesField s.ι s.inj).toAlgebra
  have t : target s.E dst₁ = MF25.ReflectionSixthPacket.Labels.pencil s.ι (coeffs s.k) :=
    specialized_input s.ι s.inj
  have tiny := (small PowerSeries.X).mpr PowerSeries.constantCoeff_X
  exact MF25.ReflectionSixthPacket.Labels.normalized s.ι (coeffs s.k) s.inj
    (coeffs_independent s.k) V bound tiny _ t h

theorem packet_centered (h : s.LocalChecks) :
    let := (seriesField s.ι s.inj).toAlgebra
    ∃ V : ValuationSubring s.E,
      CenteredAtZero V.valuation ∧ Nat.card (NormalizedPacket V.valuation)=36 := by
  let := (seriesField s.ι s.inj).toAlgebra
  obtain ⟨V,c,b,p,_⟩ := s.centered
  exact ⟨V,c,s.packet_at h V b p⟩

#print axioms packet_at
#print axioms packet_centered
end SeriesContext
end
end MultiplicationBudget.BReflection.GeometricMass
