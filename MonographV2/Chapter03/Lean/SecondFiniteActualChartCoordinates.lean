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

/-- Exact original shifted directions and mixed eta at the actual valuation
ring level, for the *same* physical lift witnesses. This is what converts
true strict valuation estimates to original chart coordinate vanishing. -/
theorem secondFinite_actual_chart_coordinates (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0) (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
        (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
          (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j):
    let I:=SecondFiniteInteger q
    letI : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let α:I:=u 0-algebraMap ℚ I (3/8)*y 30
    let β:I:=u 1-algebraMap ℚ I (3/8)*y 29
    let η:I:=3*u 9
    (α:PencilSource)=actualSecondShiftedA/A ∧ (β:PencilSource)=secondFiniteShiftedB/B ∧
      (η:PencilSource)=secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B):=by
  dsimp only
  let I:=SecondFiniteInteger q
  let _ : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι:I→+*PencilSource:=I.toSubring.subtype
  let w:=secondOriginalDualRow
  let Y:=secondOriginalDualTarget
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  have hA:=congrArg TrivSqZeroExt.fst (hu 0)
  change (C (u 0)*X).eval₂ ι A=secondOriginalEvenRow.a at hA
  rw [eval₂_mul,eval₂_C,eval₂_X] at hA
  have hB:=congrArg TrivSqZeroExt.snd (hu 1)
  change B*(C (u 1)).eval₂ ι A=secondOriginalOddRow.b at hB
  rw [eval₂_C] at hB
  have hY30:=congrArg TrivSqZeroExt.fst (hy 30)
  change (C (y 30)*X).eval₂ ι A=secondOriginalTargetLabels 30 at hY30
  rw [eval₂_mul,eval₂_C,eval₂_X] at hY30
  have hY29:=congrArg TrivSqZeroExt.snd (hy 29)
  change B*(C (y 29)).eval₂ ι A=secondOriginalTargetLabels 29 at hY29
  rw [eval₂_C] at hY29
  have hE:=congrArg TrivSqZeroExt.snd (hu 9)
  change B*(C (u 9)*X).eval₂ ι A=e.snd at hE
  rw [eval₂_mul,eval₂_C,eval₂_X] at hE
  have hx0:w.x.snd=0:=secondFiniteActualX_snd_zero
  have hyc:Centered Y 32:=by rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq];exact AffineB.F_top _
  have HH:3*hOf Y (sectionT Y {w with x:=0})=secondFiniteActualH:=
    (actual_second_H_constant hyc {w with x:=0}).2.2.2.2
  have HHs:=congrArg TrivSqZeroExt.snd HH
  have He:3*e.snd=secondOriginalEvenRow.x*secondFiniteActualH.snd:=by
    change 3*(w.x.fst*(hOf Y (sectionT Y {w with x:=0})).snd+w.x.snd*(hOf Y (sectionT Y {w with x:=0})).fst)=_
    rw [hx0,zero_mul,add_zero]
    change 3*(hOf Y (sectionT Y {w with x:=0})).snd+0*(hOf Y (sectionT Y {w with x:=0})).fst=secondFiniteActualH.snd at HHs
    rw [zero_mul,add_zero] at HHs
    change _=w.x.fst*secondFiniteActualH.snd
    rw [←HHs];ring
  constructor
  · change ι (u 0-algebraMap ℚ I (3/8)*y 30)=actualSecondShiftedA/A
    rw [map_sub,map_mul,map_algebra_rat]
    apply (eq_div_iff hA0).mpr
    unfold actualSecondShiftedA
    linear_combination hA-algebraMap ℚ PencilSource (3/8)*hY30
  · constructor
    · change ι (u 1-algebraMap ℚ I (3/8)*y 29)=secondFiniteShiftedB/B
      rw [map_sub,map_mul,map_algebra_rat]
      apply (eq_div_iff hB0).mpr
      unfold secondFiniteShiftedB
      linear_combination hB-algebraMap ℚ PencilSource (3/8)*hY29
    · change ι (3*u 9)=secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B)
      rw [map_mul,map_ofNat]
      apply (eq_div_iff (mul_ne_zero hA0 hB0)).mpr
      rw [←He]
      linear_combination 3*hE

#print axioms secondFinite_actual_chart_coordinates
end
end MultiplicationBudget.BReflection.Semilinear
