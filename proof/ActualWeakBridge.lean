module

public import WeakPaperJetModel
public import WeakNormalRows
public import StructureCompetition.SevenMarks.Data
public import StructureCompetition.PencilSelection.ChartParameters

@[expose] public section
namespace Chapter10.WeakJacobian.Paper
open Polynomial
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open StructureCompetition.SevenMarks
open scoped Polynomial
noncomputable section
set_option linter.unusedSimpArgs false
abbrev Raw := Fin 45 → ℝ
def rawPrefix (x : Raw) : Prefix := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7⟩
def rawUpperArm (x : Raw) : Quad := ⟨x 8,x 9,x 10,x 11⟩
def rawLowerArm (x : Raw) : Quad := ⟨1,x 12,x 13,x 14⟩
def rawUpperRows (x : Raw) : Rows := ⟨x 15,x 16,x 17,x 18,x 19,x 20⟩
def rawLowerRows (x : Raw) : Rows := ⟨x 21,x 22,x 23,x 24,x 25,x 26⟩
def rawOld (P : Prefix) (a b c d e f : ℝ) : ℝ[X] :=
  C a*P.T + C b*P.H + C c*P.L + C d*X^2 + C e*X + C f
theorem rawOld_mem (P : Prefix) (a b c d e f : ℝ) : rawOld P a b c d e f ∈ P.V := by
  have h : rawOld P a b c d e f =
      oldSlots P a b c (d+c*P.d) (e+c*P.e) f := by
    simp only [rawOld,oldSlots,fourSlots,Prefix.L,quartic,map_add,map_mul]
    ring
  rw [h]
  exact oldSlots_mem P a b c (d+c*P.d) (e+c*P.e) f

def rawData (x : Raw) : StructureCompetition.SevenMarks.Data where
  P := rawPrefix x
  a := (quadVector (rawUpperArm x),rowsVector (rawUpperRows x),
    oldVector (rawOld (rawPrefix x) (x 27) (x 28) (x 29) (x 30) (x 31) (x 32)))
  W := ![x 12,x 13,x 14]
  N := rowsVector (rawLowerRows x)
  oldG := oldVector (rawOld (rawPrefix x) (x 33) (x 34) (x 35) (x 36) (x 37) (x 38))
  oldY := oldVector (rawOld (rawPrefix x) (x 39) (x 40) (x 41) (x 42) (x 43) (x 44))

theorem rawData_w (x : Raw) : (rawData x).w = rawLowerArm x := rfl
theorem paper_H (x : Raw) : pHsum6 x = (rawPrefix x).H := by
  simp only [pX8, pH6, pH5, pH4, pH3, pH2, pH1, pHsum1, pHsum2, pHsum3, pHsum4, pHsum5, pHsum6, rawPrefix, Prefix.H, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, mul_one, one_mul]
  ring
theorem paper_L (x : Raw) : pLsum2 x = (rawPrefix x).L := by
  simp only [pX4, pL2, pL1, pLsum1, pLsum2, rawPrefix, Prefix.L, quartic, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, mul_one, one_mul]
  ring
theorem paper_T (x : Raw) : pT x = (rawPrefix x).T := by rw [pT,paper_H,paper_L,Prefix.T]
theorem paper_P (x : Raw) : pPsum3 x = (rawPrefix x).operand (rawUpperArm x) := by
  simp only [pX1, pX2, pPv8, pPm8, pPv9, pPm9, pPv10, pPm10, pPv11, pPm11, pPsum1, pPsum2, pPsum3, rawUpperArm, Prefix.operand, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring
theorem paper_W (x : Raw) : pWplus x = (rawPrefix x).operand (rawLowerArm x) := by
  simp only [pX1, pX2, pWv12, pWm12, pWv13, pWm13, pWv14, pWm14, pWsum1, pWsum2, pWplus, rawLowerArm, Prefix.operand, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring
theorem paper_M (x : Raw) : pMsum5 x = (rawPrefix x).rows (rawUpperRows x) := by
  simp only [pX1, pX2, pB0, pB1, pB2, pB3, pB4, pB5, pMv15, pMm15, pMv16, pMm16, pMv17, pMm17, pMv18, pMm18, pMv19, pMm19, pMv20, pMm20, pMsum1, pMsum2, pMsum3, pMsum4, pMsum5, rawUpperRows, Prefix.rows, Prefix.low, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring
theorem paper_N (x : Raw) : pNsum5 x = (rawPrefix x).rows (rawLowerRows x) := by
  simp only [pX1, pX2, pB0, pB1, pB2, pB3, pB4, pB5, pNv21, pNm21, pNv22, pNm22, pNv23, pNm23, pNv24, pNm24, pNv25, pNm25, pNv26, pNm26, pNsum1, pNsum2, pNsum3, pNsum4, pNsum5, rawLowerRows, Prefix.rows, Prefix.low, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring
theorem paper_FV (x : Raw) : pFVsum5 x = rawOld (rawPrefix x) (x 27) (x 28) (x 29) (x 30) (x 31) (x 32) := by
  simp only [pX0, pX1, pX2, pFVv27, pFVm27, pFVv28, pFVm28, pFVv29, pFVm29, pFVv30, pFVm30, pFVv31, pFVm31, pFVv32, pFVm32, pFVsum1, pFVsum2, pFVsum3, pFVsum4, pFVsum5, rawOld, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring
theorem paper_GV (x : Raw) : pGVsum5 x = rawOld (rawPrefix x) (x 33) (x 34) (x 35) (x 36) (x 37) (x 38) := by
  simp only [pX0, pX1, pX2, pGVv33, pGVm33, pGVv34, pGVm34, pGVv35, pGVm35, pGVv36, pGVm36, pGVv37, pGVm37, pGVv38, pGVm38, pGVsum1, pGVsum2, pGVsum3, pGVsum4, pGVsum5, rawOld, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring
theorem paper_YV (x : Raw) : pYVsum5 x = rawOld (rawPrefix x) (x 39) (x 40) (x 41) (x 42) (x 43) (x 44) := by
  simp only [pX0, pX1, pX2, pYVv39, pYVm39, pYVv40, pYVm40, pYVv41, pYVm41, pYVv42, pYVm42, pYVv43, pYVm43, pYVv44, pYVm44, pYVsum1, pYVsum2, pYVsum3, pYVsum4, pYVsum5, rawOld, paper_H, paper_L, paper_T,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, map_one, mul_one, one_mul]
  ring

theorem actual_raw_F (x : Raw) : (rawData x).F = pFsum3 x := by
  rw [StructureCompetition.SevenMarks.Data.F,assembly_eq,frame,pFsum3,pFsum2,pFsum1,pTT,pTP,
      paper_T,paper_P,paper_M,paper_FV]
  simp only [rawData,quad_vector,rows_vector]
  rw [old_vector_eq (rawOld_mem (rawPrefix x) (x 27) (x 28) (x 29) (x 30) (x 31) (x 32))]
  ring

theorem actual_raw_G (x : Raw) : (rawData x).G = pGsum2 x := by
  rw [StructureCompetition.SevenMarks.Data.G,frame,pGsum2,pGsum1,pTW,paper_T,paper_W,paper_N,paper_GV]
  simp only [StructureCompetition.SevenMarks.Data.b,quad_vector,rawData_w,rawData,rows_vector]
  rw [old_vector_eq (rawOld_mem (rawPrefix x) (x 33) (x 34) (x 35) (x 36) (x 37) (x 38))]
  norm_num [StructureCompetition.SevenMarks.Data.w, rawLowerArm]

theorem actual_raw_Y (x : Raw) : (rawData x).Y = pYout x := by
  rw [StructureCompetition.SevenMarks.Data.Y,actual_raw_F,actual_raw_G,pYout,pFG,paper_YV]
  simp only [rawData]
  rw [old_vector_eq (rawOld_mem (rawPrefix x) (x 39) (x 40) (x 41) (x 42) (x 43) (x 44))]

theorem actual_raw_derivative (z w : Raw) (k : ℕ) :
    HasDerivAt (fun t : ℝ => ((rawData (fun i => z i + t*w i)).Y).coeff k)
      ((dYout z w).coeff k) 0 := by
  simpa only [actual_raw_Y] using actualWeakOutput_polynomial_directional z w k

#print axioms actual_raw_Y
#print axioms actual_raw_derivative
end
end Chapter10.WeakJacobian.Paper

namespace Chapter10.WeakJacobian.Paper
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false
def actualDelta (x : Raw) (t : ℝ) : ℝ :=
  let y := (rawData x).curve
  y.axes.2.1 * y.atRow t 1 - y.axes.1 * y.atRow t 2

def actualNumerator (x : Raw) (t : ℝ) : ℝ :=
  let y := (rawData x).curve
  y.axes.2.1 * y.atRow t 3 - y.axes.1 * y.atRow t 4

set_option maxHeartbeats 3000000 in
theorem actual_delta_expr (x : Raw) (t : ℚ) : (delta t).eval x = actualDelta x t := by
  norm_num [delta, esub, vt, ut, aRow, bRow, crossArm, sqArm, linArm, term, ve, ce, Expr.eval,
    actualDelta, StructureCompetition.SevenMarks.Data.curve, Curve.atRow, Curve.panel, rawData, StructureCompetition.SevenMarks.Data.w, rawPrefix,
    rawUpperArm, rawUpperRows, rawLowerRows, axes, Prefix.u, Prefix.v, Prefix.h,
    StructureCompetition.SignedGluing.readSquare, squareTest, sqRows, productRows, Rows.combine, polar, StructureCompetition.SevenMarks.Q, arcRows,
    quad_vector, rows_vector, rowsVector, quadVector, readQuad, readRows]
  ring

set_option maxHeartbeats 3000000 in
theorem actual_numerator_expr (x : Raw) (t : ℚ) : (numerator t).eval x = actualNumerator x t := by
  norm_num [numerator, esub, vt, ut, cRow, dRow, lowerArm, sqArm, linArm, term, ve, ce, Expr.eval,
    actualNumerator, StructureCompetition.SevenMarks.Data.curve, Curve.atRow, Curve.panel, rawData, StructureCompetition.SevenMarks.Data.w, rawPrefix,
    rawUpperArm, rawUpperRows, rawLowerRows, axes, Prefix.u, Prefix.v, Prefix.h,
    StructureCompetition.SignedGluing.readSquare, squareTest, sqRows, productRows, Rows.combine, polar, StructureCompetition.SevenMarks.Q, arcRows,
    quad_vector, rows_vector, rowsVector, quadVector, readQuad, readRows]
  ring

theorem actual_normal_expr (x : Raw) (t : ℚ) :
    (normalExpr t).eval x = actualNumerator x t - (ratioVal t : ℝ)*actualDelta x t := by
  simp only [normalExpr, esub, Expr.eval, ce]
  rw [actual_delta_expr, actual_numerator_expr]
  ring

#print axioms actual_delta_expr
#print axioms actual_numerator_expr
#print axioms actual_normal_expr
end
end Chapter10.WeakJacobian.Paper
