import FirstPoleLift

/-! Construct a closed overfield for the actual change of parameter.
The inclusion is a ring map on the entire power series ring, so evaluating
a branch never requires a topology on the algebraic closure. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

structure SeriesContext where
  k : Type
  E : Type
  [coeffField : Field k]
  [overField : Field E]
  [rational : Algebra (L 31) k]
  [coeffZero : CharZero k]
  [overZero : CharZero E]
  [closed : IsAlgClosed k]
  [alg : IsAlgClosed E]
  ι : PowerSeries k →+* E
  inj : Function.Injective ι

attribute [local instance] SeriesContext.coeffField SeriesContext.overField
  SeriesContext.rational SeriesContext.coeffZero SeriesContext.overZero
  SeriesContext.closed SeriesContext.alg

def closedSeries (k : Type) [Field k] [Algebra (L 31) k] [CharZero k] [IsAlgClosed k] :
    SeriesContext := by
  let F := FractionRing (PowerSeries k)
  let E := AlgebraicClosure F
  let ι := (algebraMap F E).comp (algebraMap (PowerSeries k) F)
  have hi : Function.Injective ι :=
    (algebraMap F E).injective.comp (IsFractionRing.injective (PowerSeries k) F)
  have : CharZero E := by
    constructor
    intro m n h
    have ht : (m : PowerSeries k) = (n : PowerSeries k) := hi (by
      rw [map_natCast,map_natCast]
      exact h)
    exact Nat.cast_injective ((show (m : k) = (n : k) from by
      simpa only [map_natCast] using congrArg PowerSeries.constantCoeff ht))
  exact { k := k, E := E, ι := ι, inj := hi }

def originalContext : SeriesContext := closedSeries (AlgebraicClosure (L 31))

theorem SeriesContext.centered (s : SeriesContext) :
    let := (seriesField s.ι s.inj).toAlgebra
    ∃ V : ValuationSubring s.E,
      CenteredAtZero V.valuation ∧
      (∀ z : PowerSeries s.k, V.valuation (s.ι z) ≤ 1) ∧
      (∀ z : PowerSeries s.k, V.valuation (s.ι z) < 1 ↔ PowerSeries.constantCoeff z = 0) ∧
      target s.E dst₁ = s.ι ∘ inputSeries s.k ∧
      AlgebraicIndependent ℚ (coeffs s.k) ∧
      AlgebraicIndependent ℚ (target s.E dst₁) ∧
      target s.E dst₁ 29 = s.ι ((PowerSeries.X : PowerSeries s.k)^15) *
        s.ι (PowerSeries.C (coeffs s.k 29)) :=
  series_realization s.ι s.inj

#print axioms originalContext
#print axioms SeriesContext.centered
end
end MultiplicationBudget.BReflection.GeometricMass
