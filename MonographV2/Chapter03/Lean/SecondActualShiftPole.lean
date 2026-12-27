import SecondActualCorrectedShift
import SecondOriginalPoleBounds

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

def shiftB := ((secS secondOriginalDualTarget shiftBasePoint).coeff 5).snd

theorem actual_shift_second_row :
    shiftB + secondOriginalOddRow.g*secondOriginalEvenRow.u -
      secondOriginalEvenRow.x*secondOriginalOddRow.r = 0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z := shiftBasePoint
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hx : w.x.snd=0 := secondFiniteActualX_snd_zero
  have hu : w.u.snd=0 := secondFiniteActualU_snd_zero
  have h5 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have eq : (secS Y w).coeff 5=(secS Y z).coeff 5+w.g*w.u-w.x*w.r :=
    (actual_second_corrected_shift hy w).2.1
  have h := congrArg TrivSqZeroExt.snd (eq.symm.trans h5)
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ x y:DualNumber PencilSource,(x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _=>rfl,
    hx,hu,mul_zero,zero_mul,add_zero,zero_add] at h
  exact h

theorem actual_shift_pole_excluded {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation PencilSource Γ)
    (hf : 0 < V secondOriginalEvenRow.f) (hb : V (shiftb+1) < 1)
    (hJ : V (shiftJ-5*secondOriginalEvenRow.f)=V secondOriginalEvenRow.f)
    (h5 : V (5:PencilSource) ≤ 1) (hg : V secondOriginalOddRow.g < 1)
    (hr : V secondOriginalOddRow.r ≤ 1)
    (hA : V shiftA ≤ V secondOriginalEvenRow.f * (max 1 (V secondOriginalEvenRow.x))^3)
    (hC : V shiftC ≤ V secondOriginalEvenRow.f * (max 1 (V secondOriginalEvenRow.x))^3)
    (har : V (shifta*secondOriginalOddRow.r) ≤ V secondOriginalEvenRow.f)
    (hB : 1 < V secondOriginalEvenRow.x → V shiftB=(V secondOriginalEvenRow.x)^3) :
    V secondOriginalEvenRow.x ≤ 1 ∧ V secondOriginalEvenRow.u ≤ 1 ∧
      V (secondOriginalEvenRow.x*secondOriginalEvenRow.s) ≤ V secondOriginalEvenRow.f :=
  shift_pole_or_finite V shiftA shiftB shiftC secondOriginalEvenRow.f
    secondOriginalOddRow.g secondOriginalEvenRow.x secondOriginalEvenRow.s
    shiftJ shifta shiftb secondOriginalOddRow.r secondOriginalEvenRow.u
    hf hb hJ h5 hg hr hA hC har hB actual_shift_rows.1 actual_shift_second_row actual_shift_rows.2

#print axioms actual_shift_second_row
#print axioms actual_shift_pole_excluded
end
end MultiplicationBudget.BReflection.Semilinear
