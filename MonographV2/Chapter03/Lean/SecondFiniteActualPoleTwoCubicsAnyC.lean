import SecondFiniteActualReciprocalGradeAnyC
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
theorem secondFinite_actual_pole_two_cubics_any_c (q:SecondActualPrime) (A B:PencilSource)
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
    (hx:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let W:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let R3:=shiftR3 Q W U
    V ((R3.coeff 6).fst/A+(secondOriginalEvenRow.f/A)*
      (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3))<1 ∧
    V ((R3.coeff 5).snd/B+(secondOriginalOddRow.g/B)*
      (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3))<1:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let Q:=finiteHighQ Y w e
  let W:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  let R0:=shiftR0 Q W
  let R1:=shiftR1 Q W U
  let R2:=shiftR2 Q W U
  let R3:=shiftR3 Q W U
  let x:=secondOriginalEvenRow.x
  let u:=secondOriginalEvenRow.u
  let g:=secondFiniteValGrade V (V A) (V B) hA
  have hg':g.Good R0 ∧ g.Good R1 ∧ g.Good R2 ∧ g.Good R3:=
    secondFinite_actual_reciprocal_grade_any_c q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht
  have hdiv {p S:PencilSource} (h:V p≤V S):V (p/S)≤1:=by
    rw [map_div₀]
    exact div_le_one_of_le₀ h zero_le
  have hc6 (P:(DualNumber PencilSource)[X]) (h:g.Good P):V ((P.coeff 6).fst/A)≤1:=
    hdiv (h 6).2
  have hc5 (P:(DualNumber PencilSource)[X]) (h:g.Good P):V ((P.coeff 5).snd/B)≤1:=
    hdiv (h 5).2
  have hrows:=secondFinite_actual_cubic_rows
  dsimp only at hrows
  have he6:(R0.coeff 6).fst+(R1.coeff 6).fst*x+(R2.coeff 6).fst*x^2+(R3.coeff 6).fst*x^3+
      secondOriginalEvenRow.f*u-x*secondOriginalEvenRow.s=0:=by
    have H:(R0.coeff 6).fst+x*(R1.coeff 6).fst+x^2*(R2.coeff 6).fst+x^3*(R3.coeff 6).fst+
      secondOriginalEvenRow.f*u-x*secondOriginalEvenRow.s=0:=hrows.1
    rw [mul_comm x (R1.coeff 6).fst,mul_comm (x^2) (R2.coeff 6).fst,mul_comm (x^3) (R3.coeff 6).fst] at H
    exact H
  have he5:(R0.coeff 5).snd+(R1.coeff 5).snd*x+(R2.coeff 5).snd*x^2+(R3.coeff 5).snd*x^3+
      secondOriginalOddRow.g*u-x*secondOriginalOddRow.r=0:=by
    have H:(R0.coeff 5).snd+x*(R1.coeff 5).snd+x^2*(R2.coeff 5).snd+x^3*(R3.coeff 5).snd+
      secondOriginalOddRow.g*u-x*secondOriginalOddRow.r=0:=hrows.2
    rw [mul_comm x (R1.coeff 5).snd,mul_comm (x^2) (R2.coeff 5).snd,mul_comm (x^3) (R3.coeff 5).snd] at H
    exact H
  constructor
  · exact second_finite_pole_cubic V x u secondOriginalEvenRow.f
      (R0.coeff 6).fst (R1.coeff 6).fst (R2.coeff 6).fst (R3.coeff 6).fst
      secondOriginalEvenRow.s A hA0 hx (hc6 R0 hg'.1) (hc6 R1 hg'.2.1) (hc6 R2 hg'.2.2.1)
      (hdiv hs) he6
  · exact second_finite_pole_cubic V x u secondOriginalOddRow.g
      (R0.coeff 5).snd (R1.coeff 5).snd (R2.coeff 5).snd (R3.coeff 5).snd
      secondOriginalOddRow.r B hB0 hx (hc5 R0 hg'.1) (hc5 R1 hg'.2.1) (hc5 R2 hg'.2.2.1)
      (hdiv hr) he5

#print axioms secondFinite_actual_pole_two_cubics_any_c
end
end MultiplicationBudget.BReflection.Semilinear
