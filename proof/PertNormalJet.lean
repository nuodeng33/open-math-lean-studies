module

public import WeakRootBranch
public import PertRows
public import PertSample

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open Chapter10.SevenMarkRationalCertificate
noncomputable section
set_option linter.unusedSimpArgs false
def coeffExpr (i : Fin 6) : Expr 45 :=
  let f := if i.val<3 then numerator else delta
  match i.val%3 with
  | 0 => f 0
  | 1 => (ce (1/2)).mul (esub (f 1) (f (-1)))
  | _ => (ce (1/2)).mul (esub ((f 1).add (f (-1))) ((ce 2).mul (f 0)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem coeff_jet (i : Fin 6) (j : Fin 45) :
    (coeffExpr i).jet baseQ (unitQ j) = entry Perturbed.Tab.normalCoef i.val j.val := by
  fin_cases i <;> revert j <;> decide +kernel
def comb (x : ℝ) (f : Fin 6 → ℝ) (a b c : Fin 6) := f a + x*(f b + x*f c)
theorem actualNumerator_comb (x : Raw45) (t : ℝ) :
    actualNumerator x t=comb t (fun i => (coeffExpr i).eval x) 0 1 2 := by
  simp [comb,coeffExpr,ce,esub,Expr.eval, actual_numerator_expr]
  simp only [actualNumerator]
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h,rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows]
  norm_num
  ring
theorem actualDelta_comb (x : Raw45) (t : ℝ) :
    actualDelta x t=comb t (fun i => (coeffExpr i).eval x) 3 4 5 := by
  simp [comb,coeffExpr,ce,esub,Expr.eval, actual_delta_expr]
  simp only [actualDelta]
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h,rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows]
  norm_num
  ring
#print axioms coeff_jet
#print axioms actualNumerator_comb
#print axioms actualDelta_comb
end
end Chapter10.WeakJacobian.Paper.Pert
