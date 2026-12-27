import SecondFiniteActualConstantSlopes
import SecondFiniteActualHighRow
import SecondActualDualGrade

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- The actual constant c is first-even. This is a statement about the
original source extraction, not a residue-specialized surrogate. -/
theorem secondFinite_actual_c_snd_zero : secondOriginalDualRow.c.snd=0:=by
  let D:=AffineB.twelfth secondOriginalDualSource
  let W:=wOf (AffineB.F secondOriginalDualSource) D
  have hD:=good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have hW:=actual_secondDivisions_graded
  dsimp only at hW
  have hD0:(D.coeff 0).snd=0:=(hD 0).1
  have hD4:(D.coeff 4).snd=0:=(hD 4).1
  have hW0:(W.coeff 0).snd=0:=(hW.2.1 0).1
  change (D.coeff 0).snd-((D.coeff 4).fst*(W.coeff 0).snd+
    (D.coeff 4).snd*(W.coeff 0).fst)=0
  rw [hD0,hD4,hW0];ring

/-- The three literal constant-pole slopes extracted on the physical
second-pencil point, with the actual c=0 intercepts. This is the exact
scalar input of the valuation constant-pole estimate. -/
theorem secondFinite_actual_scalar_constant_slopes :
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let z:RowInput (DualNumber PencilSource):={w with c:=0}
    let e:=w.x*hOf Y (sectionT Y w)
    let v:=secV Y w
    secondOriginalEvenRow.c*e.snd=((secRsub Y z).coeff 11).snd ∧
    2*secondOriginalEvenRow.c*secondOriginalEvenRow.s= -((secRsub Y z).coeff 10).fst ∧
    secondOriginalEvenRow.c*(2*secondOriginalOddRow.r-(v.coeff 6).fst*e.snd)= -((secRsub Y z).coeff 9).snd ∧
    (v.coeff 6).fst=secondOriginalTargetLabels (30:Fin 31)-2*secondOriginalEvenRow.a:=by
  dsimp only
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let z:RowInput (DualNumber PencilSource):={w with c:=0}
  let e:=w.x*hOf Y (sectionT Y w)
  let v:=secV Y w
  have hy:Centered Y 32:=by rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq];exact AffineB.F_top _
  have hY:=good_F (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  change (secondDualGrade (fractionSign P31)).Good (AffineB.F secondOriginalDualSource) at hY
  rw [secondOriginalDual_target_eq] at hY
  have hD:=good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have ha0:w.a.snd=0:=(hD 10).1
  have h30:=hY 30
  have hY30:(Y.coeff 30).snd=0:=h30.1
  have hV: v.coeff 6=Y.coeff 30-2*w.a:=(actual_second_H_constant hy w).1
  have hV0:(v.coeff 6).snd=0:=by
    rw [hV]
    change (Y.coeff 30).snd-(2*w.a.snd+0*w.a.fst)=0
    rw [hY30,ha0];ring
  have hC0:w.c.snd=0:=secondFinite_actual_c_snd_zero
  have h:=second_finite_actual_constant_slopes hy w
  dsimp only at h
  have h11:=congrFun secondOriginalDual_rows_zero (4:Fin 11)
  have h10:=congrFun secondOriginalDual_rows_zero (5:Fin 11)
  have h9:=congrFun secondOriginalDual_rows_zero (6:Fin 11)
  change (secRsub Y w).coeff 11=0 at h11
  change (secRsub Y w).coeff 10=0 at h10
  change (secRsub Y w).coeff 9=0 at h9
  rw [h11] at h
  rw [h10] at h
  rw [h9] at h
  have J11:=congrArg TrivSqZeroExt.snd h.1
  have J10:=congrArg TrivSqZeroExt.fst h.2.1
  have h9' : (0:DualNumber PencilSource)=(secRsub Y z).coeff 9+
      w.c*(2*w.r-(v.coeff 6)*e):=by
    simpa only [v,e,mul_assoc] using h.2.2
  have J9:=congrArg TrivSqZeroExt.snd h9'
  change 0=((secRsub Y z).coeff 11).snd-(w.c.fst*e.snd+w.c.snd*e.fst) at J11
  change 0=((secRsub Y z).coeff 10).fst+2*w.c.fst*w.s.fst at J10
  change 0=((secRsub Y z).coeff 9).snd+
    (w.c.fst*(2*w.r.snd+0*w.r.fst-((v.coeff 6).fst*e.snd+(v.coeff 6).snd*e.fst))+
      w.c.snd*(2*w.r.fst-(v.coeff 6).fst*e.fst)) at J9
  rw [hC0,zero_mul,add_zero] at J11
  rw [hC0,hV0] at J9
  simp only [zero_mul,add_zero] at J9
  have h30label:secondOriginalDualTarget.coeff (30:Fin 31).val=
      secondDualTargetLabels secondOriginalTargetLabels (30:Fin 31):=by
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬ (30:Fin 31).val=32 by decide,ite_false,zero_add]
  have h30eq:(Y.coeff 30).fst=secondOriginalTargetLabels (30:Fin 31):=by
    change (secondOriginalDualTarget.coeff (30:Fin 31).val).fst=_
    rw [h30label]
    rfl
  have JV:=congrArg TrivSqZeroExt.fst hV
  change (v.coeff 6).fst=(Y.coeff 30).fst-2*w.a.fst at JV
  rw [h30eq] at JV
  refine ⟨?_,?_,?_,JV⟩
  · change w.c.fst*e.snd=((secRsub Y z).coeff 11).snd
    linear_combination J11
  · change 2*w.c.fst*w.s.fst= -((secRsub Y z).coeff 10).fst
    linear_combination -J10
  · change w.c.fst*(2*w.r.snd-(v.coeff 6).fst*e.snd)= -((secRsub Y z).coeff 9).snd
    linear_combination -J9

#print axioms secondFinite_actual_c_snd_zero
#print axioms secondFinite_actual_scalar_constant_slopes
end
end MultiplicationBudget.BReflection.Semilinear
