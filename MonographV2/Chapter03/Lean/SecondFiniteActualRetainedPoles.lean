import SecondFiniteActualChart1Exclusion
import SecondFiniteActualChart3Exclusion

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
  MultiplicationBudget.BReflection.QuarterRank MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000
local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

theorem secondFinite_actual_retained_poles_excluded (q:SecondActualPrime)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource trueParam)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤1)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤
      (actualSecondHeightOne q).valuation PencilSource trueParam)
    (hg:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤
      (actualSecondHeightOne q).valuation PencilSource trueParam)
    (hr:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.r≤1)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    (hc:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.c≤1)
    (hp:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x ∨
      1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.u):False:=by
  by_cases hx:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x
  · rcases lt_or_ge ((actualSecondHeightOne q).valuation PencilSource (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)) 1 with hv|hv
    · exact secondFinite_actual_chart0_excluded q ha hb hd hf hg hs hr ht hc hx hv
    · exact secondFinite_actual_chart1_excluded q ha hb hd hf hg hs hr ht hc hx hv
  · exact secondFinite_actual_chart3_excluded q ha hb hd hf hg hs hr ht hc (le_of_not_gt hx)
      (hp.resolve_left hx)

#print axioms secondFinite_actual_retained_poles_excluded
end
end MultiplicationBudget.BReflection.Semilinear
