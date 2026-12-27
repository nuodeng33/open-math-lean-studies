import SecondPoleLinkTenReduction
import SecondPoleLinkAcquire
import SecondFiniteGradedLow
import SecondOriginalGap

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_ten_labels :
    let y := secondOriginalTargetLabels
    (8*y 27-7*y 30*y 29=8*(trueParam*secondN)) ∧
    (8*y 26-7*y 30*y 28=8*(trueParam*Q secondTrueY false)) ∧
    (8*y 25-7*y 29*y 28=8*Q secondTrueY true) := by
  let y := secondTrueY
  let z := trueParam
  have h30 : secondOriginalTargetLabels 30=y 30*z := by
    unfold y secondTrueY z
    rw [secondOriginalTargetLabels,scale,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h29 : secondOriginalTargetLabels 29=y 29 := by
    unfold y secondTrueY
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
  have h28 : secondOriginalTargetLabels 28=y 28 := by
    unfold y secondTrueY
    rw [secondOriginalTargetLabels,scale,show dst₂ (28:Fin 31)%2=0 by decide,pow_zero,mul_one]
  have h27 : secondOriginalTargetLabels 27=y 27*z := by
    unfold y secondTrueY z
    rw [secondOriginalTargetLabels,scale,show dst₂ (27:Fin 31)%2=1 by decide,pow_one]
  have h26 : secondOriginalTargetLabels 26=y 26*z := by
    unfold y secondTrueY z
    rw [secondOriginalTargetLabels,scale,show dst₂ (26:Fin 31)%2=1 by decide,pow_one]
  have h25 : secondOriginalTargetLabels 25=y 25 := by
    unfold y secondTrueY
    rw [secondOriginalTargetLabels,scale,show dst₂ (25:Fin 31)%2=0 by decide,pow_zero,mul_one]
  dsimp only
  rw [h30,h29,h28,h27,h26,h25]
  unfold y z secondN Q
  rw [show midSlot false=26 from rfl,show midSlot true=25 from rfl,
    show topSlot false=30 from rfl,show topSlot true=29 from rfl]
  constructor
  · ring
  constructor <;> ring

theorem second_cut_ten_zero :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    tenCut (vOf Y T) (wOf Y T) (secR Y w)=0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  have h (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6) : cut V (secR Y w) j=0 := by
    have hz : (secRsub Y w).coeff j=0 := by
      rcases hj with rfl|rfl|rfl
      · exact congrFun secondOriginalDual_rows_zero (10:Fin 11)
      · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
      exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j (by omega)] at hz
    exact hz
  dsimp only
  rw [tenCut,h 3 (by decide),h 5 (by decide),h 6 (by decide)]
  ring

#print axioms second_ten_labels
#print axioms second_cut_ten_zero

end
end MultiplicationBudget.BReflection.Semilinear

