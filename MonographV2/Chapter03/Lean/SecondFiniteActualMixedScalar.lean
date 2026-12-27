import SecondFiniteHighReciprocalGrade
import SecondFiniteDirectionScales
import SecondActualDualGrade
import SecondFiniteActualHighRow
import SecondFiniteActualMixedCubic

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- The literal mixed J8 coefficient in original physical scalar coordinates.
This removes no direction and introduces no valuation premise. -/
theorem secondFinite_actual_J8_scalar :
    secondFiniteActualJ8.snd=8*secondFiniteActualH1.snd+
      24*(actualSecondShiftedA*secondOriginalOddRow.g+secondFiniteShiftedB*secondOriginalEvenRow.f)-
      4*(secondOriginalEvenRow.x*secondFiniteActualH.snd):=by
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
  have hx0:w.x.snd=0:=secondFiniteActualX_snd_zero
  have hterm:(3*(a8*w.g+b8*w.f)).snd=
      24*(actualSecondShiftedA*secondOriginalOddRow.g+secondFiniteShiftedB*secondOriginalEvenRow.f):=by
    change 3*(a8.fst*w.g.snd+a8.snd*w.g.fst+(b8.fst*w.f.snd+b8.snd*w.f.fst))+0*_= _
    rw [ha8,hb8,ha8s,hb8f]
    change 3*(8*actualSecondShiftedA*secondOriginalOddRow.g+0*secondOriginalDualRow.g.fst+(0*secondOriginalDualRow.f.snd+8*secondFiniteShiftedB*secondOriginalEvenRow.f))+0*_= _
    ring
  unfold secondFiniteActualJ8
  change 8*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst+(3*(a8*w.g+b8*w.f)).snd-
    (4*w.x.fst*secondFiniteActualH.snd+(4*w.x.snd+0*w.x.fst)*secondFiniteActualH.fst)=_
  rw [hterm,hx0]
  change 8*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst+
    24*(actualSecondShiftedA*secondOriginalOddRow.g+secondFiniteShiftedB*secondOriginalEvenRow.f)-
    (4*secondOriginalEvenRow.x*secondFiniteActualH.snd+(4*0+0*secondOriginalEvenRow.x)*secondFiniteActualH.fst)=_
  ring

#print axioms secondFinite_actual_J8_scalar
end
end MultiplicationBudget.BReflection.Semilinear
