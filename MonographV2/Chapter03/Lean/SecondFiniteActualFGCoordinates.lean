import SecondFiniteActualLabelProjection
import SecondFiniteActualHighProjection

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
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

/-- The two literal f/g normalized source coordinates of the same original
physical lift, in the actual valuation ring. -/
theorem secondFinite_actual_fg_coordinates (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0) (u:Fin 10→SecondFiniteInteger q)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
      (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j):
    ((u 3:PencilSource)=secondOriginalEvenRow.f/A) ∧ ((u 4:PencilSource)=secondOriginalOddRow.g/B):=by
  let I:=SecondFiniteInteger q
  let ι:I→+*PencilSource:=I.toSubring.subtype
  have hF:=congrArg TrivSqZeroExt.fst (hu 3)
  change (C (u 3)*X).eval₂ ι A=secondOriginalEvenRow.f at hF
  rw [eval₂_mul,eval₂_C,eval₂_X] at hF
  have hG:=congrArg TrivSqZeroExt.snd (hu 4)
  change B*(C (u 4)).eval₂ ι A=secondOriginalOddRow.g at hG
  rw [eval₂_C] at hG
  constructor
  · exact (eq_div_iff hA0).mpr hF
  · apply (eq_div_iff hB0).mpr
    rw [mul_comm]
    exact hG

#print axioms secondFinite_actual_fg_coordinates
end
end MultiplicationBudget.BReflection.Semilinear
