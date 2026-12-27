import SecondFiniteActualReciprocalGradeAnyC
import SecondFiniteActualPoleTwoCubicsAnyC
import SecondFiniteActualLeading
import SecondFiniteActualCubicRows
import SecondFiniteCubicLimit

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

/-! Original physical two normalized high cubic rows at the x-pole. -/
theorem secondFinite_actual_pole_v_zero_shifts (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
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
    (hx:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x)
    (hv:(actualSecondHeightOne q).valuation PencilSource (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)<1):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    V (actualSecondShiftedA/A)<1 ∧ V (secondFiniteShiftedB/B)<1:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let v:=secondOriginalEvenRow.u/secondOriginalEvenRow.x^3
  have hF:V (secondOriginalEvenRow.f/A)≤1:=by rw [map_div₀];exact div_le_one_of_le₀ hf zero_le
  have hG:V (secondOriginalOddRow.g/B)≤1:=by rw [map_div₀];exact div_le_one_of_le₀ hg zero_le
  have hfv:V ((secondOriginalEvenRow.f/A)*v)<1:=by
    rw [map_mul]
    calc
      _≤1*V v:=mul_le_mul_of_nonneg_right hF zero_le
      _<1:=by simpa only [one_mul] using hv
  have hgv:V ((secondOriginalOddRow.g/B)*v)<1:=by
    rw [map_mul]
    calc
      _≤1*V v:=mul_le_mul_of_nonneg_right hG zero_le
      _<1:=by simpa only [one_mul] using hv
  obtain ⟨ha',hb'⟩:=secondFinite_actual_pole_two_cubics_any_c q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht hx
  have H:=secondFinite_actual_leading
  dsimp only at H
  rw [H.1] at ha'
  rw [H.2.1] at hb'
  have h1:V (-8*actualSecondShiftedA/A)<1:=by
    have hh:=V.map_sub_lt ha' hfv
    dsimp only [v] at hh
    simpa only [add_sub_cancel_right] using hh
  have h2:V (-8*secondFiniteShiftedB/B)<1:=by
    have hh:=V.map_sub_lt hb' hgv
    dsimp only [v] at hh
    simpa only [add_sub_cancel_right] using hh
  have h8:V (8:PencilSource)=1:=secondAdic_nat_unit q 8 (by decide)
  have hneg:V (-8:PencilSource)=1:=by rw [V.map_neg,h8]
  rw [mul_div_assoc,map_mul,hneg,one_mul] at h1 h2
  exact ⟨h1,h2⟩

#print axioms secondFinite_actual_pole_v_zero_shifts
end
end MultiplicationBudget.BReflection.Semilinear
