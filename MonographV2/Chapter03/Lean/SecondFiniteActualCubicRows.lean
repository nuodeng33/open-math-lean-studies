import SecondFiniteHighReciprocalGrade
import SecondActualDualGrade
import SecondFiniteActualHighRow

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- The actual quartic displacement u is first-even. This derives from
original extracted coefficients, not from a normalized chart assumption. -/
theorem secondFiniteActualU_snd_zero : secondOriginalDualRow.u.snd=0:=by
  let z:=secondOriginalDualSource
  let Y:=AffineB.F z
  let D:=AffineB.twelfth z
  let V:=vOf Y D
  let g:=secondDualGrade (fractionSign P31)
  have hV:g.Good V:=actual_secondDivisions_graded.1
  have hD:g.Good D:=good_twelfth g actual_secondDual_aligned
  have h0:(V.coeff 0).snd=0:=(hV 0).1
  have h4:(D.coeff 4).snd=0:=(hD 4).1
  have hC:(AffineB.octic z).coeff 0=z 0:=by
    simp [AffineB.octic,lin4,lin2,coeff_X_pow,coeff_X,coeff_C]
  have hz:(z 0).snd=0:=(actual_secondDual_aligned (0:Fin 31)).1
  change (V.coeff 0).snd+((2:DualNumber PencilSource).fst*(D.coeff 4).snd+
    (2:DualNumber PencilSource).snd*(D.coeff 4).fst)-((AffineB.octic z).coeff 0).snd=0
  rw [hC,hz,h0,h4,show (2:DualNumber PencilSource).snd=0 from rfl]
  ring

/-- The original E1/E2 equations, in the physical scalar coefficient field,
are the exact cubics required by the previously verified pole limit. -/
theorem secondFinite_actual_cubic_rows :
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let R0:=shiftR0 Q V
    let R1:=shiftR1 Q V U
    let R2:=shiftR2 Q V U
    let R3:=shiftR3 Q V U
    let x:=secondOriginalEvenRow.x
    let u:=secondOriginalEvenRow.u
    (R0.coeff 6).fst+x*(R1.coeff 6).fst+x^2*(R2.coeff 6).fst+x^3*(R3.coeff 6).fst+
        secondOriginalEvenRow.f*u-x*secondOriginalEvenRow.s=0 ∧
    (R0.coeff 5).snd+x*(R1.coeff 5).snd+x^2*(R2.coeff 5).snd+x^3*(R3.coeff 5).snd+
        secondOriginalOddRow.g*u-x*secondOriginalOddRow.r=0:=by
  dsimp only
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let z:RowInput (DualNumber PencilSource):={w with c:=0,s:=0,r:=0,u:=0}
  have hy:Centered Y 32:=by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h6:=finiteHighReciprocal_actual hy w 6 (by decide)
  have h5:=finiteHighReciprocal_actual hy w 5 (by decide)
  dsimp only at h6 h5
  have he:=actual_second_corrected_shift hy w
  dsimp only at he
  have hE1:(secS Y w).coeff 6=0:=congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have hE2:(secS Y w).coeff 5=0:=congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have he1:=he.1
  have he2:=he.2.1
  rw [hE1,h6] at he1
  rw [hE2,h5] at he2
  have hx:w.x.snd=0:=secondFiniteActualX_snd_zero
  have hu:w.u.snd=0:=secondFiniteActualU_snd_zero
  have h1:=congrArg TrivSqZeroExt.fst he1
  have h2:=congrArg TrivSqZeroExt.snd he2
  simp only [TrivSqZeroExt.fst_zero,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
    show ∀ a b:DualNumber PencilSource,(a*b).fst=a.fst*b.fst from fun _ _=>rfl,
    pow_succ,pow_zero,one_mul] at h1
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ a b:DualNumber PencilSource,(a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _=>rfl,
    show ∀ a b:DualNumber PencilSource,(a*b).fst=a.fst*b.fst from fun _ _=>rfl,
    pow_succ,pow_zero,hx,hu,
    one_mul,zero_mul,mul_zero,zero_add,add_zero] at h2
  constructor
  · simpa only [secondOriginalEvenRow,pow_succ,pow_zero,one_mul] using h1.symm
  · simpa only [secondOriginalEvenRow,secondOriginalOddRow,pow_succ,pow_zero,one_mul,mul_comm w.u.fst w.g.snd] using h2.symm

#print axioms secondFiniteActualU_snd_zero
#print axioms secondFinite_actual_cubic_rows
end
end MultiplicationBudget.BReflection.Semilinear
