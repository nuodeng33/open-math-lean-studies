import SecondFiniteActualLowInputs
import SecondFiniteActualEtaAll
import SecondFiniteActualConstantScalar
import SecondFiniteHighReciprocalGrade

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

/-! True original q reciprocal cubic bounds at arbitrary c: the high program uses c=0 and does not require integrality of physical c. -/
theorem secondFinite_actual_reciprocal_grade_any_c (q:SecondActualPrime) (A B:PencilSource)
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
    :
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let g:=secondFiniteValGrade V (V A) (V B) hA
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let W:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    g.Good (shiftR0 Q W) ∧ g.Good (shiftR1 Q W U) ∧
    g.Good (shiftR2 Q W U) ∧ g.Good (shiftR3 Q W U):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let g:=secondFiniteValGrade V (V A) (V B) hA
  let w:=secondOriginalDualRow
  let Y:=secondOriginalDualTarget
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  have hY:g.Good Y:=secondFinite_target_grade q A B hA hLam hB
  have hy:Centered Y 32:=by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hrat (r:ℚ):g.pure 0 (algebraMap ℚ (DualNumber PencilSource) r):=by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource r)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) r]
    exact secondAdic_base_le_one q _
  have hη:=secondFinite_actual_eta_bound q A B hA0 hB0 hA hLam hB ha hb hd hf hg
  let w0:RowInput (DualNumber PencilSource):={w with c:=0}
  let e0:=w0.x*hOf Y (sectionT Y {w0 with x:=0})
  have hc0:V (0:PencilSource)≤1:=by rw [map_zero];exact zero_le
  have hinputs:=secondFinite_actual_low_inputs q A B 0 hA hLam hB ha hb hd hf hg hs hr ht hc0 hη
  dsimp only at hinputs
  change g.pure 10 w0.a ∧ g.pure 9 w0.b ∧ g.pure 8 w0.d ∧ g.pure 6 w0.f ∧ g.pure 5 w0.g ∧ g.pure 0 w0.t ∧
    g.pure 0 w0.c ∧ g.pure 2 w0.s ∧ g.pure 1 w0.r ∧ g.pure 3 e0 at hinputs
  obtain ⟨ha',hb',hd',hf',hg',ht',hc',hs',hr',he'⟩:=hinputs
  exact finiteHighReciprocal_good g hrat hy hY w0 e0 ha' hb' hd' hf' hg' he' ht' 

#print axioms secondFinite_actual_reciprocal_grade_any_c
end
end MultiplicationBudget.BReflection.Semilinear
