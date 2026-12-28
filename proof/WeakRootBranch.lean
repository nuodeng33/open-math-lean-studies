module

public import ActualWeakSample
public import WeakStackFullRank
public import StructureCompetition.Transition45.Implicit
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace Chapter10.WeakJacobian.Paper
open Polynomial Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped Polynomial ContDiff
noncomputable section
set_option linter.unusedSimpArgs false
def posR (i : Fin 7) : ℝ := markRat i

def combined (x : Raw45) (t : ℝ) : Quad :=
  ⟨x 8+t,x 9+t*x 12,x 10+t*x 13,x 11+t*x 14⟩
def mixedRows (x : Raw45) (t : ℝ) : Rows :=
  ⟨x 15+t*x 21,x 16+t*x 22,x 17+t*x 23,x 18+t*x 24,x 19+t*x 25,x 20+t*x 26⟩

theorem rawCurveRows (x : Raw45) (t : ℝ) :
    (rawData x).curve.atRow t =
      rowsVector (squareTest (rawPrefix x) (combined x t) (mixedRows x t)) := by
  funext i
  fin_cases i <;>
    norm_num [StructureCompetition.SevenMarks.Data.curve,Curve.atRow,Curve.panel,rawData,
      StructureCompetition.SevenMarks.Data.w,rawPrefix,rawUpperArm,rawUpperRows,rawLowerRows,
      axes,Prefix.u,Prefix.v,Prefix.h,StructureCompetition.SignedGluing.readSquare,
      squareTest,sqRows,productRows,Rows.combine,polar,StructureCompetition.SevenMarks.Q,
      arcRows,rowsVector,quadVector,readQuad,readRows,combined,mixedRows] <;> ring

def rootResidual (zt : Raw45 × ℝ) : ℝ :=
  let y := (rawData zt.1).curve
  Ra y.axes (y.atRow zt.2)

theorem base_eq : rawData centerR = Example.sample false := actual_base

theorem rootResidual_base (t : ℝ) : rootResidual (centerR,t) = 4*Example.R false t := by
  unfold rootResidual
  rw [base_eq, ← ((Example.sample false).curve.tests t).1]
  exact (Example.identity false t).1

def polyR : ℝ[X] := C (7/15)*X^7 + C (821/225)*X^6 + C (1912/375)*X^5
  - C (2884/5625)*X^4 - C (6352/1875)*X^3 - C (3664/5625)*X^2
  + C (256/625)*X + C (64/625)

theorem polyR_eval (t : ℝ) : polyR.eval t = Example.R false t := by
  norm_num [polyR,Example.R,Example.Δ,Example.C₀,Example.E₀,Example.change,Example.p,Example.A,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem rootResidual_zero (i : Fin 7) : rootResidual (centerR,posR i) = 0 := by
  rw [rootResidual_base]
  fin_cases i <;> norm_num [posR,markRat,List.getD,Example.R,Example.Δ,Example.C₀,Example.E₀,
    Example.change,Example.p,Example.A]

def rootSlope (i : Fin 7) : ℝ := 4*polyR.derivative.eval (posR i)

theorem rootSlope_ne (i : Fin 7) : rootSlope i ≠ 0 := by
  fin_cases i <;>
    norm_num [rootSlope,polyR,posR,markRat,List.getD,derivative_add,derivative_sub,
      derivative_C_mul,derivative_X_pow,derivative_C,derivative_X,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]

theorem rootDerivative (i : Fin 7) :
    HasDerivAt (fun t : ℝ => rootResidual (centerR,t)) (rootSlope i) (posR i) := by
  have he : (fun t : ℝ => rootResidual (centerR,t)) = (fun t => 4*polyR.eval t) := by
    funext t
    rw [rootResidual_base,polyR_eval]
  rw [he]
  exact (polyR.hasDerivAt (posR i)).const_mul 4

set_option maxHeartbeats 2000000 in
theorem rootAnalytic (t : ℝ) : AnalyticAt ℝ rootResidual (centerR,t) := by
  have hh : (rawPrefix centerR).h ≠ 0 := by
    change (rawPrefix baseR).h ≠ 0
    rw [actual_base_prefix]
    norm_num [Example.basePrefix,Prefix.h,Prefix.u,Prefix.v]
  apply ContDiffAt.analyticAt
  change ContDiffAt ℝ ω (fun z : Raw45 × ℝ => Ra ((rawData z.1).curve.axes) ((rawData z.1).curve.atRow z.2)) (centerR,t)
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,
    Ra,left,D,rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h]
  norm_num
  fun_prop (disch := norm_num [centerR,baseQ,List.getD])

theorem rootRegular (i : Fin 7) :
    StructureCompetition.Transition45.Regular rootResidual (centerR,posR i) := by
  let L := (fderiv ℝ rootResidual (centerR,posR i)) ∘L ContinuousLinearMap.inr ℝ Raw45 ℝ
  have ha := rootAnalytic (posR i)
  have hd := ha.differentiableAt.hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ => (centerR,t)) ((0:Raw45),1) (posR i) :=
    (hasDerivAt_const (posR i) centerR).prodMk (hasDerivAt_id' (posR i))
  have he := hd.comp_hasDerivAt (posR i) hp
  have hx : L 1 = rootSlope i := by
    exact he.unique (rootDerivative i)
  have hl (x : ℝ) : L x = rootSlope i*x := by
    have eq : x = x • (1:ℝ) := by simp
    calc
      L x = L (x • (1:ℝ)) := congrArg L eq
      _ = x • L 1 := map_smul L x 1
      _ = rootSlope i*x := by rw [hx,smul_eq_mul,mul_comm]
  let J : ℝ →L[ℝ] ℝ := (rootSlope i)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  change L.IsInvertible
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=J)
  · apply ContinuousLinearMap.ext
    intro x
    change L (J x) = x
    rw [hl]
    simp [J,rootSlope_ne i, mul_assoc]
  · apply ContinuousLinearMap.ext
    intro x
    change J (L x) = x
    rw [hl]
    simp [J,rootSlope_ne i, mul_assoc]

theorem real_root_branch (i : Fin 7) :
    ∃ u : Raw45 → ℝ, AnalyticAt ℝ u centerR ∧
      StructureCompetition.Transition45.Branch rootResidual 0 centerR (posR i) u :=
  StructureCompetition.Transition45.analytic_branch (rootAnalytic _) (rootRegular i) (rootResidual_zero i)

#print axioms rawCurveRows
#print axioms rootSlope_ne
#print axioms real_root_branch
end
end Chapter10.WeakJacobian.Paper
