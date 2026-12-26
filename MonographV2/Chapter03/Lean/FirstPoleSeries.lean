import FirstPoleRational
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Realize the parameter of the original first pencil exactly as X^15.
The valuation is centered on the original power series ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable (K : Type) [Field K] [Algebra (L 31) K]

def parameterSeries : PencilBase →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.expand K 15).toRingHom.comp (Polynomial.mapRingHom (algebraMap (L 31) K)))

theorem parameterSeries_injective : Function.Injective (parameterSeries K) :=
  (Polynomial.coe_injective K).comp
    ((Polynomial.expand_injective (R:=K) (by decide : 0 < 15)).comp
      (Polynomial.map_injective _ (algebraMap (L 31) K).injective))

theorem parameterSeries_X :
    parameterSeries K X = (PowerSeries.X : PowerSeries K)^15 := by
  change ((Polynomial.expand K 15 (X.map (algebraMap (L 31) K)) : K[X]) : PowerSeries K) = _
  rw [map_X,expand_X,coe_pow,coe_X]

theorem parameterSeries_C (a : L 31) :
    parameterSeries K (C a) = PowerSeries.C (algebraMap (L 31) K a) := by
  change ((Polynomial.expand K 15 ((C a).map (algebraMap (L 31) K)) : K[X]) : PowerSeries K) = _
  rw [map_C,expand_C,coe_C]

variable {K} {Ω : Type} [Field Ω] (ι : PowerSeries K →+* Ω) (hi : Function.Injective ι)

def seriesField : PencilField →+* Ω :=
  IsFractionRing.lift (g:=ι.comp (parameterSeries K)) (hi.comp (parameterSeries_injective K))

theorem series_on_polynomial (p : PencilBase) :
    seriesField ι hi (algebraMap PencilBase PencilField p) = ι (parameterSeries K p) :=
  IsFractionRing.lift_algebraMap _ _

theorem exists_centered_series :
    let := (seriesField ι hi).toAlgebra
    ∃ V : ValuationSubring Ω, CenteredAtZero V.valuation ∧
      (∀ z : PowerSeries K, V.valuation (ι z) ≤ 1) ∧
      (∀ z : PowerSeries K, V.valuation (ι z) < 1 ↔ PowerSeries.constantCoeff z = 0) := by
  let := (seriesField ι hi).toAlgebra
  obtain ⟨V,hv,hl⟩ := IsLocalRing.exists_factor_valuationRing ι
  let u := ι.codRestrict V.toSubring hv
  have below (z : PowerSeries K) : V.valuation (ι z) ≤ 1 := V.valuation_le_one (u z)
  have unit (z : PowerSeries K) : V.valuation (ι z) = 1 ↔ IsUnit z := by
    change V.valuation (u z : V) = 1 ↔ _
    rw [←V.valuation_eq_one_iff]
    exact ⟨isUnit_of_map_unit u z,fun h => h.map u⟩
  have pos (z : PowerSeries K) :
      V.valuation (ι z) < 1 ↔ PowerSeries.constantCoeff z = 0 := by
    rw [lt_iff_le_and_ne,and_iff_right (below z),ne_eq,unit,
        PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  refine ⟨V,⟨?_,?_⟩,below,pos⟩
  · change V.valuation (seriesField ι hi (algebraMap PencilBase PencilField X)) < 1
    rw [series_on_polynomial,parameterSeries_X,pos,map_pow,PowerSeries.constantCoeff_X]
    exact zero_pow (by decide)
  intro a ha
  change V.valuation (seriesField ι hi (algebraMap PencilBase PencilField (C a))) = 1
  rw [series_on_polynomial,parameterSeries_C,unit,PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_C,isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (algebraMap (L 31) K).injective).mpr ha

#print axioms parameterSeries_injective
#print axioms series_on_polynomial
#print axioms exists_centered_series
end
end MultiplicationBudget.BReflection.GeometricMass
