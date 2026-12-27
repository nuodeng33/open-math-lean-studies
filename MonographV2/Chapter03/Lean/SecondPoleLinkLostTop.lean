import SecondPoleLinkRows
import SecondFiniteActualChartScales
import SecondActualMixedTop

/-! Exact norm of the leading mixed slot whenever the two leading direction
coefficients dominate the parameter product. -/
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


local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_scalar_recenter :
    8*secondFiniteActualH.snd =
      960*actualSecondShiftedA*secondFiniteShiftedB +
        (8*secondOriginalTargetLabels 27-7*secondOriginalTargetLabels 30*secondOriginalTargetLabels 29) := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  have hslot (j : Fin 31) : Y.coeff j.val = secondDualTargetLabels secondOriginalTargetLabels j := by
    simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬j.val=32 by omega,ite_false,zero_add]
  have h29 : Y.coeff 29=(⟨0,secondOriginalTargetLabels 29⟩:DualNumber PencilSource) := hslot 29
  have h30 : Y.coeff 30=(⟨secondOriginalTargetLabels 30,0⟩:DualNumber PencilSource) := hslot 30
  have h27 : Y.coeff 27=(⟨0,secondOriginalTargetLabels 27⟩:DualNumber PencilSource) := hslot 27
  have ha : w.a.snd=0 := second_original_colors.1
  have hb : w.b.fst=0 := second_original_colors.2.1
  change 8*(120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+
    Y.coeff 27).snd = _
  rw [h29,h30,h27]
  change 8*(120*w.a.fst*w.b.snd+(120*w.a.snd+0*w.a.fst)*w.b.fst-
    (45*((w.a.fst*secondOriginalTargetLabels 29+w.a.snd*0)+
         (w.b.fst*0+w.b.snd*secondOriginalTargetLabels 30))+
      0*(w.a.fst*0+w.b.fst*secondOriginalTargetLabels 30))+
    (16*secondOriginalTargetLabels 30*secondOriginalTargetLabels 29+
      (16*0+0*secondOriginalTargetLabels 30)*0)+secondOriginalTargetLabels 27) = _
  rw [ha,hb,actualSecondShiftedA,secondFiniteShiftedB,map_div₀,map_ofNat,map_ofNat]
  change 8*(120*w.a.fst*w.b.snd+(120*0+0*w.a.fst)*0-
    (45*((w.a.fst*secondOriginalTargetLabels 29+0*0)+(0*0+w.b.snd*secondOriginalTargetLabels 30))+
      0*(w.a.fst*0+0*secondOriginalTargetLabels 30))+
    (16*secondOriginalTargetLabels 30*secondOriginalTargetLabels 29+
      (16*0+0*secondOriginalTargetLabels 30)*0)+secondOriginalTargetLabels 27) =
    960*(w.a.fst-3/8*secondOriginalTargetLabels 30)*(w.b.snd-3/8*secondOriginalTargetLabels 29)+
      (8*secondOriginalTargetLabels 27-7*secondOriginalTargetLabels 30*secondOriginalTargetLabels 29)
  ring

theorem second_shifted_top_norm (q : SecondActualPrime)
    (h : secondV q trueParam < secondV q actualSecondShiftedA * secondV q secondFiniteShiftedB) :
    secondV q secondFiniteActualH.snd =
      secondV q actualSecondShiftedA * secondV q secondFiniteShiftedB := by
  let V := secondV q
  let m := V actualSecondShiftedA * V secondFiniteShiftedB
  have h29 : V (secondOriginalTargetLabels 29)=1 := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have h30 : V (secondOriginalTargetLabels 30)=V trueParam := by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h27 : V (secondOriginalTargetLabels 27)=V trueParam := by
    rw [secondAdic_target_exact,show dst₂ (27:Fin 31)%2=1 by decide,pow_one]
  have h7 : V (7:PencilSource)=1 := secondAdic_nat_unit q 7 (by decide)
  have h8 : V (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h960 : V (960:PencilSource)=1 := secondAdic_nat_unit q 960 (by decide)
  have hle : V (8*secondOriginalTargetLabels 27-7*secondOriginalTargetLabels 30*secondOriginalTargetLabels 29) < m := by
    apply V.map_sub_lt
    · rw [map_mul,h8,one_mul,h27];exact h
    rw [map_mul,map_mul,h7,one_mul,h30,h29,mul_one];exact h
  have hm : V (960*actualSecondShiftedA*secondFiniteShiftedB)=m := by
    rw [map_mul,map_mul,h960,one_mul]
  have he := congrArg V second_scalar_recenter
  rw [map_mul,h8,one_mul,V.map_add_eq_of_lt_left (hle.trans_eq hm.symm),hm] at he
  exact he

#print axioms second_scalar_recenter
#print axioms second_shifted_top_norm

end
end MultiplicationBudget.BReflection.Semilinear

