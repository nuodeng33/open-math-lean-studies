import FirstPeakOcticLabelsFirstSmall
import FirstPeakOcticLabelsFirstLargeB
import FirstPeakOcticLabelsSecondSmall
import FirstPeakOcticLabelsSecondLargeA

/-! Strict separation of the two physical coefficients at a deep octic pole. The parameter μ is the fourth power of the octic scale, and may lack a fourth root in this field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

open IsLocalRing
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} {φ : E →+* ResidueField A}
    {v : Fin 31 → K} {y : Fin 31 → E} {L a b μ : K}

theorem first_gap (h : Context A φ y v L a b) (sm : A.valuation μ<1)
    (sa : A.valuation (μ*a^2)<1) (sep : A.valuation (L*b)≠1) :
    A.valuation (μ*firstPsi v L a b)<A.valuation (firstPhi v L a b) := by
  rcases le_or_gt (A.valuation a) 1 with l|l
  · rcases lt_or_gt_of_ne sep with k|k
    · exact FirstSmall.compare h l k sm
    exact FirstLargeB.compare h l k sm
  exact FirstLarge.compare h l sa

theorem second_gap (h : Context A φ y v L a b) (sm : A.valuation μ<1)
    (sa : A.valuation (μ*(L*a)^2)<1) (sep : A.valuation (L*a)≠1) :
    A.valuation (μ*secondPsi v L a b)<A.valuation (secondPhi v L a b) := by
  rcases le_or_gt (A.valuation a) 1 with l|l
  · exact SecondSmall.compare h l sm
  rcases lt_or_gt_of_ne sep with k|k
  · exact SecondLarge.compare h l k sm
  exact SecondLargeA.compare h l k sa

#print axioms first_gap
#print axioms second_gap
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
