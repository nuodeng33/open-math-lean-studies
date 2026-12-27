import SecondFiniteActualLowGrade
import SecondFiniteActualConstantScalar
import SecondFiniteConstantPoleBounds

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1200000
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
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- Original actual constant-pole slopes combined with proven physical c=0
intercept grade; eta, s and r now gain the genuine inverse-c valuation.
This consumes the original q scale bounds and high eta estimate. -/
theorem secondFinite_actual_constant_pole_bounds (q:SecondActualPrime) (A B:PencilSource)
    (hA:(actualSecondHeightOne q).valuation PencilSource A≤1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hg:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hr:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.r≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    (hc:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.c)
    (he:(actualSecondHeightOne q).valuation PencilSource
      (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤
      (actualSecondHeightOne q).valuation PencilSource A*
      (actualSecondHeightOne q).valuation PencilSource B):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    V (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤V A*V B*V secondOriginalEvenRow.c⁻¹ ∧
    V secondOriginalEvenRow.s≤V A*V secondOriginalEvenRow.c⁻¹ ∧
    V secondOriginalOddRow.r≤V B*V secondOriginalEvenRow.c⁻¹:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let z:RowInput (DualNumber PencilSource):={w with c:=0}
  let e:=w.x*hOf Y (sectionT Y w)
  let v:=secV Y w
  have hz:V (0:PencilSource)≤1:=by rw [map_zero];exact zero_le
  have h11:=secondFinite_actual_low_grade q A B 0 hA hLam hB ha hb hd hf hg hs hr ht hz he 11 (by decide)
  have h10:=secondFinite_actual_low_grade q A B 0 hA hLam hB ha hb hd hf hg hs hr ht hz he 10 (by decide)
  have h9:=secondFinite_actual_low_grade q A B 0 hA hLam hB ha hb hd hf hg hs hr ht hz he 9 (by decide)
  change ((secRsub Y z).coeff 11).fst=0 ∧ V ((secRsub Y z).coeff 11).snd≤V A*V B at h11
  change ((secRsub Y z).coeff 10).snd=0 ∧ V ((secRsub Y z).coeff 10).fst≤V A at h10
  change ((secRsub Y z).coeff 9).fst=0 ∧ V ((secRsub Y z).coeff 9).snd≤V B at h9
  have h:=secondFinite_actual_scalar_constant_slopes
  change secondOriginalEvenRow.c*e.snd=((secRsub Y z).coeff 11).snd ∧
    2*secondOriginalEvenRow.c*secondOriginalEvenRow.s= -((secRsub Y z).coeff 10).fst ∧
    secondOriginalEvenRow.c*(2*secondOriginalOddRow.r-(v.coeff 6).fst*e.snd)= -((secRsub Y z).coeff 9).snd ∧
    (v.coeff 6).fst=secondOriginalTargetLabels (30:Fin 31)-2*secondOriginalEvenRow.a at h
  have h2:V (2:PencilSource)=1:=secondAdic_nat_unit q 2 (by decide)
  have h30:V (secondOriginalTargetLabels (30:Fin 31))≤V A:=by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact hLam
  have h2a:V (2*secondOriginalEvenRow.a)≤V A:=by rw [map_mul,h2,one_mul];exact ha
  have hV6:V (v.coeff 6).fst≤V A:=by rw [h.2.2.2];exact V.map_sub_le h30 h2a
  obtain ⟨he',hs',hr'⟩:=second_finite_constant_pole_bounds V secondOriginalEvenRow.c e.snd
    secondOriginalEvenRow.s secondOriginalOddRow.r (v.coeff 6).fst
    ((secRsub Y z).coeff 11).snd ((secRsub Y z).coeff 10).fst ((secRsub Y z).coeff 9).snd
    (V A) (V B) hA hc h2 hV6 h11.2 h10.2 h9.2 h.1 h.2.1 h.2.2.1
  have hy:Centered Y 32:=by rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq];exact AffineB.F_top _
  have hH:3*hOf Y (sectionT Y w)=secondFiniteActualH:=(actual_second_H_constant hy w).2.2.2.2
  have hsnd:3*(hOf Y (sectionT Y w)).snd=secondFiniteActualH.snd:=by
    have J:=congrArg TrivSqZeroExt.snd hH
    change 3*(hOf Y (sectionT Y w)).snd+0*(hOf Y (sectionT Y w)).fst=secondFiniteActualH.snd at J
    simpa only [zero_mul,add_zero] using J
  have hE:3*e.snd=secondOriginalEvenRow.x*secondFiniteActualH.snd:=by
    change 3*(w.x.fst*(hOf Y (sectionT Y w)).snd+w.x.snd*(hOf Y (sectionT Y w)).fst)=_
    rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,zero_mul,add_zero]
    change 3*(secondOriginalEvenRow.x*(hOf Y (sectionT Y w)).snd)=_
    rw [←hsnd];ring
  have h3:V (3:PencilSource)=1:=secondAdic_nat_unit q 3 (by decide)
  refine ⟨?_,hs',hr'⟩
  rw [←hE,map_mul,h3,one_mul]
  exact he'

#print axioms secondFinite_actual_constant_pole_bounds
end
end MultiplicationBudget.BReflection.Semilinear
