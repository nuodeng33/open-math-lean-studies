import SecondPoleLinkHighExpansion
import SecondPoleLinkSharp

/-! Exact mixed slope of the second pencil in its physical variables.
No scaling hypothesis enters the identity. -/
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


open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_physical_slope :
    let y := secondOriginalTargetLabels
    2*secondFiniteActualH1.snd =
      twiceOdd secondOriginalEvenRow.a secondOriginalOddRow.b secondOriginalEvenRow.d
        (y 30) (y 29) (y 28) (y 27) (y 26) (y 25) (y 23) := by
  let y := secondOriginalTargetLabels
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z : RowInput (DualNumber PencilSource) := {w with x:=0}
  let T := sectionT Y z
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y z T := sectionT_ok hy _
  have hp : (pOf Y T).coeff 11=0 := by rw [ht.P11,show z.x=0 from rfl,zero_mul]
  have hh := slope_readout hy ht.cent ht.L7 hp
  dsimp only at hh
  rw [ht.L6,ht.L5,ht.a,ht.b,ht.d] at hh
  have hd : 2*secondFiniteActualH1 =
      twiceSlope w.a w.b w.d (Y.coeff 30) (Y.coeff 29) (Y.coeff 28)
        (Y.coeff 27) (Y.coeff 26) (Y.coeff 25) (Y.coeff 23) := by
    change 6*secondFiniteActualH1 =
      3*twiceSlope w.a w.b w.d (Y.coeff 30) (Y.coeff 29) (Y.coeff 28)
        (Y.coeff 27) (Y.coeff 26) (Y.coeff 25) (Y.coeff 23) at hh
    apply sub_eq_zero.mp
    apply three_mul_eq_zero
    linear_combination hh
  have hslot (j : Fin 31) : Y.coeff j.val = secondDualTargetLabels y j := by
    simp only [Y,y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬j.val=32 by omega,ite_false,zero_add]
  have h30 : Y.coeff 30=(⟨y 30,0⟩ : DualNumber PencilSource) := hslot 30
  have h29 : Y.coeff 29=(⟨0,y 29⟩ : DualNumber PencilSource) := hslot 29
  have h28 : Y.coeff 28=(⟨y 28,0⟩ : DualNumber PencilSource) := hslot 28
  have h27 : Y.coeff 27=(⟨0,y 27⟩ : DualNumber PencilSource) := hslot 27
  have h26 : Y.coeff 26=(⟨y 26,0⟩ : DualNumber PencilSource) := hslot 26
  have h25 : Y.coeff 25=(⟨0,y 25⟩ : DualNumber PencilSource) := hslot 25
  have h23 : Y.coeff 23=(⟨0,y 23⟩ : DualNumber PencilSource) := hslot 23
  have hc := good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have ha : w.a=⟨secondOriginalEvenRow.a,0⟩ := TrivSqZeroExt.ext rfl (hc 10).1
  have hb : w.b=⟨0,secondOriginalOddRow.b⟩ := TrivSqZeroExt.ext (hc 9).1 rfl
  have hu : w.d=⟨secondOriginalEvenRow.d,0⟩ := TrivSqZeroExt.ext rfl (hc 8).1
  rw [ha,hb,hu,h30,h29,h28,h27,h26,h25,h23] at hd
  have h := congrArg TrivSqZeroExt.snd hd
  rw [odd_slope] at h
  rw [show (2*secondFiniteActualH1).snd=2*secondFiniteActualH1.snd+0*
    secondFiniteActualH1.fst from rfl,zero_mul,add_zero] at h
  exact h

def secondMain :=
  slopeMain actualSecondShiftedA secondOriginalEvenRow.d (secondTrueY 30) (secondTrueY 28) trueParam

def secondRest :=
  let y := secondTrueY
  4*slopeRest actualSecondShiftedA secondOriginalEvenRow.d (y 30) (y 29) (y 28)
    secondN (y 26) (y 25) (y 23) trueParam - 7*y 29*(y 30)^3*trueParam^2

theorem second_slope_split :
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let y := secondTrueY
    let l := trueParam
    512*(secondFiniteActualH1.snd+a*Q y true+b*l*Q y false) =
      4*a*b*secondMain + l*secondRest + 1280*a^3*y 29-140*b*l^3*(y 30)^3 := by
  let y := secondTrueY
  let z := trueParam
  have h := second_physical_slope
  dsimp only at h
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
  have h23 : secondOriginalTargetLabels 23=y 23*z := by
    unfold y secondTrueY z
    rw [secondOriginalTargetLabels,scale,show dst₂ (23:Fin 31)%2=1 by decide,pow_one]
  have ha : secondOriginalEvenRow.a=actualSecondShiftedA+3*z*y 30/8 := by
    unfold actualSecondShiftedA
    rw [h30,map_div₀,map_ofNat,map_ofNat]
    ring
  have hb : secondOriginalOddRow.b=secondFiniteShiftedB+3*y 29/8 := by
    unfold secondFiniteShiftedB
    rw [h29,map_div₀,map_ofNat,map_ofNat]
    ring
  rw [h30,h29,h28,h27,h26,h25,h23,ha,hb] at h
  have hn : y 27=secondN+7*y 30*y 29/8 := by
    change y 27=y 27-7*y 30*y 29/8+7*y 30*y 29/8
    rw [sub_add_cancel]
  rw [hn,mul_comm (y 30) z,mul_comm (y 26) z,mul_comm (y 23) z,
    mul_comm (secondN+7*y 30*y 29/8) z] at h
  have hs := split_twice actualSecondShiftedA secondFiniteShiftedB secondOriginalEvenRow.d
    (y 30) (y 29) (y 28) secondN (y 26) (y 25) (y 23) z
  have hc : Q secondTrueY true=y 25-7*y 29*y 28/8 := rfl
  have hd : Q secondTrueY false=y 26-7*y 30*y 28/8 := rfl
  dsimp only [secondMain,secondRest]
  rw [hc,hd]
  linear_combination hs+256*h

#print axioms second_physical_slope
#print axioms secondMain
#print axioms secondRest
#print axioms second_slope_split

end
end MultiplicationBudget.BReflection.Semilinear

