import FirstPoleSeries
import FirstPolePacket
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! An algebraically closed coefficient field, a single parameter, and
the actual target appearing in the original ordered-fiber equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000

variable (K : Type) [Field K] [Algebra (L 31) K]

def coeffs (i : Fin 31) := algebraMap (L 31) K (vars 31 i)

theorem coeffs_independent [CharZero K] :
    AlgebraicIndependent ℚ (coeffs K) :=
  (labels_independent (MvPolynomial.X : Fin 31 → P 31)
    (MvPolynomial.algebraicIndependent_X _ ℚ)).map'
      (f:=rat (algebraMap (L 31) K)) (algebraMap (L 31) K).injective

def inputSeries : Fin 31 → PowerSeries K :=
  scale dst₁ ((PowerSeries.X : PowerSeries K)^15) (PowerSeries.C ∘ coeffs K)

variable {K} {Ω : Type} [Field Ω] (ι : PowerSeries K →+* Ω) (hi : Function.Injective ι)

theorem specialized_input :
    let := (seriesField ι hi).toAlgebra
    target Ω dst₁ = ι ∘ inputSeries K := by
  let := (seriesField ι hi).toAlgebra
  dsimp only
  rw [target_eq]
  funext j
  change seriesField ι hi (algebraMap PencilBase PencilField (targetPolynomials dst₁ j)) = _
  rw [series_on_polynomial,targetPolynomials,map_mul,map_pow,parameterSeries_X,parameterSeries_C]
  rfl

theorem direction29 :
    let := (seriesField ι hi).toAlgebra
    target Ω dst₁ 29 =
      ι ((PowerSeries.X : PowerSeries K)^15) * ι (PowerSeries.C (coeffs K 29)) := by
  let := (seriesField ι hi).toAlgebra
  dsimp only
  rw [specialized_input ι hi]
  change ι (PowerSeries.C (coeffs K 29) * ((PowerSeries.X : PowerSeries K)^15)^(dst₁ 29 % 2)) = _
  rw [show dst₁ 29 % 2 = 1 by decide, pow_one, map_mul, mul_comm]

variable [CharZero K] [CharZero Ω]

theorem series_realization :
    let := (seriesField ι hi).toAlgebra
    ∃ V : ValuationSubring Ω,
      CenteredAtZero V.valuation ∧
      (∀ z : PowerSeries K, V.valuation (ι z) ≤ 1) ∧
      (∀ z : PowerSeries K, V.valuation (ι z) < 1 ↔ PowerSeries.constantCoeff z = 0) ∧
      target Ω dst₁ = ι ∘ inputSeries K ∧
      AlgebraicIndependent ℚ (coeffs K) ∧
      AlgebraicIndependent ℚ (target Ω dst₁) ∧
      target Ω dst₁ 29 = ι ((PowerSeries.X : PowerSeries K)^15) *
        ι (PowerSeries.C (coeffs K 29)) := by
  let := (seriesField ι hi).toAlgebra
  obtain ⟨V,hv,hb,hp⟩ := exists_centered_series ι hi
  exact ⟨V,hv,hb,hp,specialized_input ι hi,coeffs_independent K,
    target_independent Ω _,direction29 ι hi⟩

#print axioms specialized_input
#print axioms direction29
#print axioms series_realization
end
end MultiplicationBudget.BReflection.GeometricMass
