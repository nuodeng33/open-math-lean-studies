import SixthBranchReadback
import SixthBranchFrontWins
import SixthBranchDeepWins
import SixthBranchSeriesContext

/-! The normalized packet and its original ordered center. The proof
uses the actual monic-division equations with the original free labels. -/
namespace MF25.ReflectionSixthPacket.Labels
open MultiplicationBudget Chart PowerSeries Lift.Poly.Weighted Source.Calc
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 32000

variable {K E : Type} [Field K] [CharZero K] [Field E]

theorem exact_jets (μ : NormalB.Labels K) (hm : μ 29=1) : InitialJets μ (six μ) := by
  apply Source.Sample.Tests.initial
  constructor
  · intro i
    exact test_of_wins Outer.validated (Outer.verified i) μ hm
  · intro i
    exact test_of_wins Inner.validated (Inner.verified i) μ hm

theorem initial_ratios (v : NormalB.Labels K) (hv : v 29≠0) :
    InitialJets (ratios v) (six (ratios v)) := by
  apply exact_jets
  change v 29/v 29=1
  exact div_self hv

variable [CharZero E] [IsAlgClosed K] [IsAlgClosed E]

theorem normalized_count_pencil (ι : K⟦X⟧ →+* E) (v : NormalB.Labels K)
    (hi : Function.Injective ι) (hv : AlgebraicIndependent ℚ v)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z)≤1)
    (tiny : V.valuation (ι X)<1) (y : NormalB.Labels E) (target : y=pencil ι v) :
    Nat.card (ChartPoints (Chart.physical (NormalB.target y) (center V.valuation)
      (y 29)) (y 29))=36 :=
  normalized ι v hi hv V integral tiny y target (initial_ratios v (hv.ne_zero 29))

theorem ordered_count_pencil (ι : K⟦X⟧ →+* E) (v : NormalB.Labels K)
    (hi : Function.Injective ι) (hv : AlgebraicIndependent ℚ v)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z)≤1)
    (tiny : V.valuation (ι X)<1) (y : NormalB.Labels E)
    (target : y=pencil ι v) (hy : AlgebraicIndependent ℚ y)
    (F : Polynomial E) (hf : F.coeff 32≠0) (he : NormalB.normalized F=NormalB.target y) :
    Nat.card (OrderedCenter V.valuation (y 29) F hf y hy he)=12 :=
  degree ι v hi hv V integral tiny y target hy F hf he (initial_ratios v (hv.ne_zero 29))

#print axioms exact_jets
#print axioms initial_ratios
#print axioms normalized_count_pencil
#print axioms ordered_count_pencil
end
end MF25.ReflectionSixthPacket.Labels

namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
attribute [local instance] SeriesContext.coeffField SeriesContext.overField
  SeriesContext.rational SeriesContext.coeffZero SeriesContext.overZero
  SeriesContext.closed SeriesContext.alg

namespace SeriesContext
variable (s : SeriesContext)

theorem localChecked : s.LocalChecks :=
  MF25.ReflectionSixthPacket.Labels.initial_ratios (coeffs s.k)
    ((coeffs_independent s.k).ne_zero 29)

theorem packet36 :
    let := (seriesField s.ι s.inj).toAlgebra
    ∃ V : ValuationSubring s.E,
      CenteredAtZero V.valuation ∧ Nat.card (NormalizedPacket V.valuation)=36 :=
  s.packet_centered s.localChecked

#print axioms localChecked
#print axioms packet36
end SeriesContext
end
end MultiplicationBudget.BReflection.GeometricMass
