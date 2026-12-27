import SecondOriginalBounds
import SecondFiniteActualCubicRows

/-! The scalar displacement rows over the actual second pencil.
The first tangent variable has square zero. Neither sign is specialized. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 18000
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

def shiftBasePoint : RowInput (DualNumber PencilSource) :=
  {secondOriginalDualRow with c:=0,s:=0,r:=0,u:=0}
def shiftA := ((secS secondOriginalDualTarget shiftBasePoint).coeff 6).fst
def shiftC := (shiftedConstraint secondOriginalDualTarget shiftBasePoint).snd/8
def shiftJ := (shiftedSlope secondOriginalDualTarget secondOriginalDualRow).snd/8
def shifta := (8*secondOriginalDualRow.a - 3*secondOriginalDualTarget.coeff 30).fst/8
def shiftb := (8*secondOriginalDualRow.b - 3*secondOriginalDualTarget.coeff 29).snd/8

theorem actual_shift_rows :
    let w := secondOriginalEvenRow
    let r := secondOriginalOddRow.r
    shiftA + w.f*w.u - w.x*w.s = 0 ∧
      shiftC + shiftJ*w.u + 5*w.x*(shifta*r+shiftb*w.s) = 0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z := shiftBasePoint
  let a := 8*w.a-3*Y.coeff 30
  let b := 8*w.b-3*Y.coeff 29
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hD := good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have ha0 : w.a.snd=0 := (hD 10).1
  have hb0 : w.b.fst=0 := (hD 9).1
  have h30 : (Y.coeff 30).snd=0 := by
    change (secondOriginalDualTarget.coeff (30:Fin 31).val).snd=0
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(30:Fin 31).val=32 by decide,ite_false,zero_add]
    rfl
  have h29 : (Y.coeff 29).fst=0 := by
    change (secondOriginalDualTarget.coeff (29:Fin 31).val).fst=0
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(29:Fin 31).val=32 by decide,ite_false,zero_add]
    rfl
  have ha : a.snd=0 := by
    change 8*w.a.snd+0*w.a.fst-(3*(Y.coeff 30).snd+0*(Y.coeff 30).fst)=0
    rw [ha0,h30]
    ring
  have hb : b.fst=0 := by
    change 8*w.b.fst-3*(Y.coeff 29).fst=0
    rw [hb0,h29]
    ring
  have hx : w.x.snd=0 := secondFiniteActualX_snd_zero
  have hu : w.u.snd=0 := secondFiniteActualU_snd_zero
  have h6 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have h5 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have h3 : (secS Y w).coeff 3=0 := congrFun secondOriginalDual_rows_zero (3:Fin 11)
  have hs := actual_second_corrected_shift hy w
  have he : shiftedConstraint Y w =
      shiftedConstraint Y z + shiftedSlope Y w*w.u + 5*w.x*(a*w.r+b*w.s) := hs.2.2.1
  have hz : shiftedConstraint Y w=0 := by rw [shiftedConstraint,h6,h5,h3];ring
  have hh : (secS Y w).coeff 6=(secS Y z).coeff 6+w.f*w.u-w.x*w.s := hs.1
  refine ⟨congrArg TrivSqZeroExt.fst (hh.symm.trans h6),?_⟩
  have h := congrArg TrivSqZeroExt.snd (he.symm.trans hz)
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,
    show ∀ x y:DualNumber PencilSource,(x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _=>rfl,
    show ∀ x y:DualNumber PencilSource,(x*y).fst=x.fst*y.fst from fun _ _=>rfl,
    show (5:DualNumber PencilSource).snd=0 from rfl,
    show (5:DualNumber PencilSource).fst=(5:PencilSource) from rfl,
    ha,hb,hx,hu,mul_zero,zero_mul,add_zero,zero_add] at h
  change (shiftedConstraint Y z).snd/8 + ((shiftedSlope Y w).snd/8)*w.u.fst +
    5*w.x.fst*((a.fst/8)*w.r.snd+(b.snd/8)*w.s.fst) = 0
  linear_combination h/8

theorem actual_shift_integral {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation PencilSource Γ)
    (hf : 0 < V secondOriginalEvenRow.f) (hb : V (shiftb+1) < 1)
    (hJ : V (shiftJ-5*secondOriginalEvenRow.f)=V secondOriginalEvenRow.f)
    (h5 : V (5:PencilSource) ≤ 1) (hx : V secondOriginalEvenRow.x ≤ 1)
    (hA : V shiftA ≤ V secondOriginalEvenRow.f)
    (hC : V shiftC ≤ V secondOriginalEvenRow.f)
    (har : V (shifta*secondOriginalOddRow.r) ≤ V secondOriginalEvenRow.f) :
    V secondOriginalEvenRow.u ≤ 1 ∧
    V (secondOriginalEvenRow.x*secondOriginalEvenRow.s) ≤ V secondOriginalEvenRow.f :=
  corrected_shift_bounds V _ _ _ _ _ _ _ _ _ _ hf hb hJ h5 hx hA hC har
    actual_shift_rows.1 actual_shift_rows.2

#print axioms actual_shift_rows
#print axioms actual_shift_integral
end
end MultiplicationBudget.BReflection.Semilinear
