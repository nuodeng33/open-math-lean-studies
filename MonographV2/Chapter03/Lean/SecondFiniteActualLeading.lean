import SecondFiniteHighReciprocalGrade
import SecondFiniteDirectionScales
import SecondActualDualGrade
import SecondFiniteActualHighRow

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- The actual original shifted a,b, not unshifted raw D10/D9, give the
three original top coefficients after taking physical scalar components.
The factor 1920 is 3*8*80, before dividing the transformed mixed row by 8. -/
theorem secondFinite_actual_leading :
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let R3:=shiftR3 Q V U
    (R3.coeff 6).fst= -8*actualSecondShiftedA ∧
    (R3.coeff 5).snd= -8*secondFiniteShiftedB ∧
    3*(8*R3.coeff 3-Y.coeff 29*R3.coeff 6-Y.coeff 30*R3.coeff 5).snd=
      1920*actualSecondShiftedA*secondFiniteShiftedB-8*secondFiniteActualH.snd:=by
  dsimp only
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let a8:=8*w.a-3*Y.coeff 30
  let b8:=8*w.b-3*Y.coeff 29
  have hy:Centered Y 32:=by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hD:=good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have ha0:w.a.snd=0:=(hD 10).1
  have hb0:w.b.fst=0:=(hD 9).1
  have hy30:Y.coeff 30=secondDualTargetLabels secondOriginalTargetLabels (30:Fin 31):=by
    change secondOriginalDualTarget.coeff (30:Fin 31).val=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,show ¬(30:Fin 31).val=32 by decide,ite_false,zero_add]
  have hy29:Y.coeff 29=secondDualTargetLabels secondOriginalTargetLabels (29:Fin 31):=by
    change secondOriginalDualTarget.coeff (29:Fin 31).val=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,show ¬(29:Fin 31).val=32 by decide,ite_false,zero_add]
  have h30f:(Y.coeff 30).fst=secondOriginalTargetLabels (30:Fin 31):=by rw [hy30];rfl
  have h30s:(Y.coeff 30).snd=0:=by rw [hy30];rfl
  have h29f:(Y.coeff 29).fst=0:=by rw [hy29];rfl
  have h29s:(Y.coeff 29).snd=secondOriginalTargetLabels (29:Fin 31):=by rw [hy29];rfl
  have ha8:a8.fst=8*actualSecondShiftedA:=by
    unfold a8 actualSecondShiftedA
    change 8*w.a.fst-3*(Y.coeff 30).fst=8*(w.a.fst-algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (30:Fin 31))
    rw [h30f]
    norm_num
    ring
  have hb8:b8.snd=8*secondFiniteShiftedB:=by
    unfold b8 secondFiniteShiftedB
    change 8*w.b.snd+0*w.b.fst-(3*(Y.coeff 29).snd+0*(Y.coeff 29).fst)=_
    rw [h29s]
    norm_num [secondOriginalOddRow]
    ring
  have ha8s:a8.snd=0:=by
    change 8*w.a.snd+0*w.a.fst-(3*(Y.coeff 30).snd+0*(Y.coeff 30).fst)=0
    rw [ha0,h30s];ring
  have hb8f:b8.fst=0:=by
    change 8*w.b.fst-3*(Y.coeff 29).fst=0
    rw [hb0,h29f];ring
  have H:=finiteHighReciprocal_leading hy w
  dsimp only at H
  have H6:=congrArg TrivSqZeroExt.fst H.1
  have H5:=congrArg TrivSqZeroExt.snd H.2.1
  have H3d:=H.2.2
  rw [mul_assoc (30:DualNumber PencilSource)] at H3d
  have H3:=congrArg TrivSqZeroExt.snd H3d
  change _ = -a8.fst at H6
  change _ = -b8.snd at H5
  change 3*(_ : PencilSource)+0*(_ : PencilSource)=
    30*(a8.fst*b8.snd+a8.snd*b8.fst)+0*(a8.fst*b8.fst)-
      (8*secondFiniteActualH.snd+0*secondFiniteActualH.fst) at H3
  rw [ha8,hb8,ha8s,hb8f] at H3
  rw [ha8] at H6
  rw [hb8] at H5
  refine ⟨?_,?_,?_⟩
  · linear_combination H6
  · linear_combination H5
  · calc
      _=30*(8*actualSecondShiftedA*(8*secondFiniteShiftedB))-8*secondFiniteActualH.snd:=by
        simp only [zero_mul,mul_zero,add_zero] at H3
        dsimp only [Y,w] at H3
        exact H3
      _=_:=by ring

#print axioms secondFinite_actual_leading
end
end MultiplicationBudget.BReflection.Semilinear
