module

public import CoefficientExpression

@[expose] public section
namespace Chapter10.WeakJacobian.Paper
open Polynomial
open scoped Polynomial
abbrev Point := Fin 45 → ℚ
variable {K : Type*} [Field K] [CharZero K]
set_option linter.unusedSectionVars false
def eX0 : EPoly 45 := EP_monomial 0 (.c 1)
noncomputable def pX0 (_z : Fin 45 → K) : K[X] := monomial 0 1
theorem denotes_X0 (z : Fin 45 → K) : EP_denotes eX0 z (pX0 z) := by
  simpa [eX0, pX0, Expr.eval] using (EP_monomial_denotes 0 (.c 1) z)

def eX1 : EPoly 45 := EP_monomial 1 (.c 1)
noncomputable def pX1 (_z : Fin 45 → K) : K[X] := monomial 1 1
theorem denotes_X1 (z : Fin 45 → K) : EP_denotes eX1 z (pX1 z) := by
  simpa [eX1, pX1, Expr.eval] using (EP_monomial_denotes 1 (.c 1) z)

def eX2 : EPoly 45 := EP_monomial 2 (.c 1)
noncomputable def pX2 (_z : Fin 45 → K) : K[X] := monomial 2 1
theorem denotes_X2 (z : Fin 45 → K) : EP_denotes eX2 z (pX2 z) := by
  simpa [eX2, pX2, Expr.eval] using (EP_monomial_denotes 2 (.c 1) z)

def eX4 : EPoly 45 := EP_monomial 4 (.c 1)
noncomputable def pX4 (_z : Fin 45 → K) : K[X] := monomial 4 1
theorem denotes_X4 (z : Fin 45 → K) : EP_denotes eX4 z (pX4 z) := by
  simpa [eX4, pX4, Expr.eval] using (EP_monomial_denotes 4 (.c 1) z)

def eX8 : EPoly 45 := EP_monomial 8 (.c 1)
noncomputable def pX8 (_z : Fin 45 → K) : K[X] := monomial 8 1
theorem denotes_X8 (z : Fin 45 → K) : EP_denotes eX8 z (pX8 z) := by
  simpa [eX8, pX8, Expr.eval] using (EP_monomial_denotes 8 (.c 1) z)

def eH6 : EPoly 45 := EP_monomial 6 (.v 2)
noncomputable def pH6 (z : Fin 45 → K) : K[X] := monomial 6 (z 2)
theorem denotes_H6 (z : Fin 45 → K) : EP_denotes eH6 z (pH6 z) := by
  simpa [eH6, pH6, Expr.eval] using (EP_monomial_denotes 6 (.v 2) z)

def eH5 : EPoly 45 := EP_monomial 5 (.v 3)
noncomputable def pH5 (z : Fin 45 → K) : K[X] := monomial 5 (z 3)
theorem denotes_H5 (z : Fin 45 → K) : EP_denotes eH5 z (pH5 z) := by
  simpa [eH5, pH5, Expr.eval] using (EP_monomial_denotes 5 (.v 3) z)

def eH4 : EPoly 45 := EP_monomial 4 (.v 4)
noncomputable def pH4 (z : Fin 45 → K) : K[X] := monomial 4 (z 4)
theorem denotes_H4 (z : Fin 45 → K) : EP_denotes eH4 z (pH4 z) := by
  simpa [eH4, pH4, Expr.eval] using (EP_monomial_denotes 4 (.v 4) z)

def eH3 : EPoly 45 := EP_monomial 3 (.v 5)
noncomputable def pH3 (z : Fin 45 → K) : K[X] := monomial 3 (z 5)
theorem denotes_H3 (z : Fin 45 → K) : EP_denotes eH3 z (pH3 z) := by
  simpa [eH3, pH3, Expr.eval] using (EP_monomial_denotes 3 (.v 5) z)

def eH2 : EPoly 45 := EP_monomial 2 (.v 6)
noncomputable def pH2 (z : Fin 45 → K) : K[X] := monomial 2 (z 6)
theorem denotes_H2 (z : Fin 45 → K) : EP_denotes eH2 z (pH2 z) := by
  simpa [eH2, pH2, Expr.eval] using (EP_monomial_denotes 2 (.v 6) z)

def eH1 : EPoly 45 := EP_monomial 1 (.v 7)
noncomputable def pH1 (z : Fin 45 → K) : K[X] := monomial 1 (z 7)
theorem denotes_H1 (z : Fin 45 → K) : EP_denotes eH1 z (pH1 z) := by
  simpa [eH1, pH1, Expr.eval] using (EP_monomial_denotes 1 (.v 7) z)

def eHsum1 : EPoly 45 := EP_add eX8 eH6
noncomputable def pHsum1 (z : Fin 45 → K) : K[X] := pX8 z + pH6 z
theorem denotes_Hsum1 (z : Fin 45 → K) : EP_denotes eHsum1 z (pHsum1 z) :=
  EP_add_denotes (denotes_X8 z) (denotes_H6 z)

def eHsum2 : EPoly 45 := EP_add eHsum1 eH5
noncomputable def pHsum2 (z : Fin 45 → K) : K[X] := pHsum1 z + pH5 z
theorem denotes_Hsum2 (z : Fin 45 → K) : EP_denotes eHsum2 z (pHsum2 z) :=
  EP_add_denotes (denotes_Hsum1 z) (denotes_H5 z)

def eHsum3 : EPoly 45 := EP_add eHsum2 eH4
noncomputable def pHsum3 (z : Fin 45 → K) : K[X] := pHsum2 z + pH4 z
theorem denotes_Hsum3 (z : Fin 45 → K) : EP_denotes eHsum3 z (pHsum3 z) :=
  EP_add_denotes (denotes_Hsum2 z) (denotes_H4 z)

def eHsum4 : EPoly 45 := EP_add eHsum3 eH3
noncomputable def pHsum4 (z : Fin 45 → K) : K[X] := pHsum3 z + pH3 z
theorem denotes_Hsum4 (z : Fin 45 → K) : EP_denotes eHsum4 z (pHsum4 z) :=
  EP_add_denotes (denotes_Hsum3 z) (denotes_H3 z)

def eHsum5 : EPoly 45 := EP_add eHsum4 eH2
noncomputable def pHsum5 (z : Fin 45 → K) : K[X] := pHsum4 z + pH2 z
theorem denotes_Hsum5 (z : Fin 45 → K) : EP_denotes eHsum5 z (pHsum5 z) :=
  EP_add_denotes (denotes_Hsum4 z) (denotes_H2 z)

def eHsum6 : EPoly 45 := EP_add eHsum5 eH1
noncomputable def pHsum6 (z : Fin 45 → K) : K[X] := pHsum5 z + pH1 z
theorem denotes_Hsum6 (z : Fin 45 → K) : EP_denotes eHsum6 z (pHsum6 z) :=
  EP_add_denotes (denotes_Hsum5 z) (denotes_H1 z)

def eL2 : EPoly 45 := EP_monomial 2 (.v 0)
noncomputable def pL2 (z : Fin 45 → K) : K[X] := monomial 2 (z 0)
theorem denotes_L2 (z : Fin 45 → K) : EP_denotes eL2 z (pL2 z) := by
  simpa [eL2, pL2, Expr.eval] using (EP_monomial_denotes 2 (.v 0) z)

def eL1 : EPoly 45 := EP_monomial 1 (.v 1)
noncomputable def pL1 (z : Fin 45 → K) : K[X] := monomial 1 (z 1)
theorem denotes_L1 (z : Fin 45 → K) : EP_denotes eL1 z (pL1 z) := by
  simpa [eL1, pL1, Expr.eval] using (EP_monomial_denotes 1 (.v 1) z)

def eLsum1 : EPoly 45 := EP_add eX4 eL2
noncomputable def pLsum1 (z : Fin 45 → K) : K[X] := pX4 z + pL2 z
theorem denotes_Lsum1 (z : Fin 45 → K) : EP_denotes eLsum1 z (pLsum1 z) :=
  EP_add_denotes (denotes_X4 z) (denotes_L2 z)

def eLsum2 : EPoly 45 := EP_add eLsum1 eL1
noncomputable def pLsum2 (z : Fin 45 → K) : K[X] := pLsum1 z + pL1 z
theorem denotes_Lsum2 (z : Fin 45 → K) : EP_denotes eLsum2 z (pLsum2 z) :=
  EP_add_denotes (denotes_Lsum1 z) (denotes_L1 z)

def eT : EPoly 45 := EP_mul eHsum6 eLsum2
noncomputable def pT (z : Fin 45 → K) : K[X] := pHsum6 z * pLsum2 z
theorem denotes_T (z : Fin 45 → K) : EP_denotes eT z (pT z) :=
  EP_mul_denotes (denotes_Hsum6 z) (denotes_Lsum2 z)

def eB0 : EPoly 45 := EP_mul eHsum6 eHsum6
noncomputable def pB0 (z : Fin 45 → K) : K[X] := pHsum6 z * pHsum6 z
theorem denotes_B0 (z : Fin 45 → K) : EP_denotes eB0 z (pB0 z) :=
  EP_mul_denotes (denotes_Hsum6 z) (denotes_Hsum6 z)

def eB1 : EPoly 45 := EP_mul eHsum6 eX2
noncomputable def pB1 (z : Fin 45 → K) : K[X] := pHsum6 z * pX2 z
theorem denotes_B1 (z : Fin 45 → K) : EP_denotes eB1 z (pB1 z) :=
  EP_mul_denotes (denotes_Hsum6 z) (denotes_X2 z)

def eB2 : EPoly 45 := EP_mul eHsum6 eX1
noncomputable def pB2 (z : Fin 45 → K) : K[X] := pHsum6 z * pX1 z
theorem denotes_B2 (z : Fin 45 → K) : EP_denotes eB2 z (pB2 z) :=
  EP_mul_denotes (denotes_Hsum6 z) (denotes_X1 z)

def eB3 : EPoly 45 := EP_mul eLsum2 eX2
noncomputable def pB3 (z : Fin 45 → K) : K[X] := pLsum2 z * pX2 z
theorem denotes_B3 (z : Fin 45 → K) : EP_denotes eB3 z (pB3 z) :=
  EP_mul_denotes (denotes_Lsum2 z) (denotes_X2 z)

def eB4 : EPoly 45 := EP_mul eLsum2 eX1
noncomputable def pB4 (z : Fin 45 → K) : K[X] := pLsum2 z * pX1 z
theorem denotes_B4 (z : Fin 45 → K) : EP_denotes eB4 z (pB4 z) :=
  EP_mul_denotes (denotes_Lsum2 z) (denotes_X1 z)

def eB5 : EPoly 45 := EP_monomial 3 (.c 1)
noncomputable def pB5 (_z : Fin 45 → K) : K[X] := monomial 3 1
theorem denotes_B5 (z : Fin 45 → K) : EP_denotes eB5 z (pB5 z) := by
  simpa [eB5, pB5, Expr.eval] using (EP_monomial_denotes 3 (.c 1) z)

def ePv8 : EPoly 45 := EP_monomial 0 (.v 8)
noncomputable def pPv8 (z : Fin 45 → K) : K[X] := monomial 0 (z 8)
theorem denotes_Pv8 (z : Fin 45 → K) : EP_denotes ePv8 z (pPv8 z) := by
  simpa [ePv8, pPv8, Expr.eval] using (EP_monomial_denotes 0 (.v 8) z)

def ePm8 : EPoly 45 := EP_mul ePv8 eHsum6
noncomputable def pPm8 (z : Fin 45 → K) : K[X] := pPv8 z * pHsum6 z
theorem denotes_Pm8 (z : Fin 45 → K) : EP_denotes ePm8 z (pPm8 z) :=
  EP_mul_denotes (denotes_Pv8 z) (denotes_Hsum6 z)

def ePv9 : EPoly 45 := EP_monomial 0 (.v 9)
noncomputable def pPv9 (z : Fin 45 → K) : K[X] := monomial 0 (z 9)
theorem denotes_Pv9 (z : Fin 45 → K) : EP_denotes ePv9 z (pPv9 z) := by
  simpa [ePv9, pPv9, Expr.eval] using (EP_monomial_denotes 0 (.v 9) z)

def ePm9 : EPoly 45 := EP_mul ePv9 eLsum2
noncomputable def pPm9 (z : Fin 45 → K) : K[X] := pPv9 z * pLsum2 z
theorem denotes_Pm9 (z : Fin 45 → K) : EP_denotes ePm9 z (pPm9 z) :=
  EP_mul_denotes (denotes_Pv9 z) (denotes_Lsum2 z)

def ePv10 : EPoly 45 := EP_monomial 0 (.v 10)
noncomputable def pPv10 (z : Fin 45 → K) : K[X] := monomial 0 (z 10)
theorem denotes_Pv10 (z : Fin 45 → K) : EP_denotes ePv10 z (pPv10 z) := by
  simpa [ePv10, pPv10, Expr.eval] using (EP_monomial_denotes 0 (.v 10) z)

def ePm10 : EPoly 45 := EP_mul ePv10 eX2
noncomputable def pPm10 (z : Fin 45 → K) : K[X] := pPv10 z * pX2 z
theorem denotes_Pm10 (z : Fin 45 → K) : EP_denotes ePm10 z (pPm10 z) :=
  EP_mul_denotes (denotes_Pv10 z) (denotes_X2 z)

def ePv11 : EPoly 45 := EP_monomial 0 (.v 11)
noncomputable def pPv11 (z : Fin 45 → K) : K[X] := monomial 0 (z 11)
theorem denotes_Pv11 (z : Fin 45 → K) : EP_denotes ePv11 z (pPv11 z) := by
  simpa [ePv11, pPv11, Expr.eval] using (EP_monomial_denotes 0 (.v 11) z)

def ePm11 : EPoly 45 := EP_mul ePv11 eX1
noncomputable def pPm11 (z : Fin 45 → K) : K[X] := pPv11 z * pX1 z
theorem denotes_Pm11 (z : Fin 45 → K) : EP_denotes ePm11 z (pPm11 z) :=
  EP_mul_denotes (denotes_Pv11 z) (denotes_X1 z)

def ePsum1 : EPoly 45 := EP_add ePm8 ePm9
noncomputable def pPsum1 (z : Fin 45 → K) : K[X] := pPm8 z + pPm9 z
theorem denotes_Psum1 (z : Fin 45 → K) : EP_denotes ePsum1 z (pPsum1 z) :=
  EP_add_denotes (denotes_Pm8 z) (denotes_Pm9 z)

def ePsum2 : EPoly 45 := EP_add ePsum1 ePm10
noncomputable def pPsum2 (z : Fin 45 → K) : K[X] := pPsum1 z + pPm10 z
theorem denotes_Psum2 (z : Fin 45 → K) : EP_denotes ePsum2 z (pPsum2 z) :=
  EP_add_denotes (denotes_Psum1 z) (denotes_Pm10 z)

def ePsum3 : EPoly 45 := EP_add ePsum2 ePm11
noncomputable def pPsum3 (z : Fin 45 → K) : K[X] := pPsum2 z + pPm11 z
theorem denotes_Psum3 (z : Fin 45 → K) : EP_denotes ePsum3 z (pPsum3 z) :=
  EP_add_denotes (denotes_Psum2 z) (denotes_Pm11 z)

def eWv12 : EPoly 45 := EP_monomial 0 (.v 12)
noncomputable def pWv12 (z : Fin 45 → K) : K[X] := monomial 0 (z 12)
theorem denotes_Wv12 (z : Fin 45 → K) : EP_denotes eWv12 z (pWv12 z) := by
  simpa [eWv12, pWv12, Expr.eval] using (EP_monomial_denotes 0 (.v 12) z)

def eWm12 : EPoly 45 := EP_mul eWv12 eLsum2
noncomputable def pWm12 (z : Fin 45 → K) : K[X] := pWv12 z * pLsum2 z
theorem denotes_Wm12 (z : Fin 45 → K) : EP_denotes eWm12 z (pWm12 z) :=
  EP_mul_denotes (denotes_Wv12 z) (denotes_Lsum2 z)

def eWv13 : EPoly 45 := EP_monomial 0 (.v 13)
noncomputable def pWv13 (z : Fin 45 → K) : K[X] := monomial 0 (z 13)
theorem denotes_Wv13 (z : Fin 45 → K) : EP_denotes eWv13 z (pWv13 z) := by
  simpa [eWv13, pWv13, Expr.eval] using (EP_monomial_denotes 0 (.v 13) z)

def eWm13 : EPoly 45 := EP_mul eWv13 eX2
noncomputable def pWm13 (z : Fin 45 → K) : K[X] := pWv13 z * pX2 z
theorem denotes_Wm13 (z : Fin 45 → K) : EP_denotes eWm13 z (pWm13 z) :=
  EP_mul_denotes (denotes_Wv13 z) (denotes_X2 z)

def eWv14 : EPoly 45 := EP_monomial 0 (.v 14)
noncomputable def pWv14 (z : Fin 45 → K) : K[X] := monomial 0 (z 14)
theorem denotes_Wv14 (z : Fin 45 → K) : EP_denotes eWv14 z (pWv14 z) := by
  simpa [eWv14, pWv14, Expr.eval] using (EP_monomial_denotes 0 (.v 14) z)

def eWm14 : EPoly 45 := EP_mul eWv14 eX1
noncomputable def pWm14 (z : Fin 45 → K) : K[X] := pWv14 z * pX1 z
theorem denotes_Wm14 (z : Fin 45 → K) : EP_denotes eWm14 z (pWm14 z) :=
  EP_mul_denotes (denotes_Wv14 z) (denotes_X1 z)

def eWsum1 : EPoly 45 := EP_add eWm12 eWm13
noncomputable def pWsum1 (z : Fin 45 → K) : K[X] := pWm12 z + pWm13 z
theorem denotes_Wsum1 (z : Fin 45 → K) : EP_denotes eWsum1 z (pWsum1 z) :=
  EP_add_denotes (denotes_Wm12 z) (denotes_Wm13 z)

def eWsum2 : EPoly 45 := EP_add eWsum1 eWm14
noncomputable def pWsum2 (z : Fin 45 → K) : K[X] := pWsum1 z + pWm14 z
theorem denotes_Wsum2 (z : Fin 45 → K) : EP_denotes eWsum2 z (pWsum2 z) :=
  EP_add_denotes (denotes_Wsum1 z) (denotes_Wm14 z)

def eWplus : EPoly 45 := EP_add eHsum6 eWsum2
noncomputable def pWplus (z : Fin 45 → K) : K[X] := pHsum6 z + pWsum2 z
theorem denotes_Wplus (z : Fin 45 → K) : EP_denotes eWplus z (pWplus z) :=
  EP_add_denotes (denotes_Hsum6 z) (denotes_Wsum2 z)

def eMv15 : EPoly 45 := EP_monomial 0 (.v 15)
noncomputable def pMv15 (z : Fin 45 → K) : K[X] := monomial 0 (z 15)
theorem denotes_Mv15 (z : Fin 45 → K) : EP_denotes eMv15 z (pMv15 z) := by
  simpa [eMv15, pMv15, Expr.eval] using (EP_monomial_denotes 0 (.v 15) z)

def eMm15 : EPoly 45 := EP_mul eMv15 eB0
noncomputable def pMm15 (z : Fin 45 → K) : K[X] := pMv15 z * pB0 z
theorem denotes_Mm15 (z : Fin 45 → K) : EP_denotes eMm15 z (pMm15 z) :=
  EP_mul_denotes (denotes_Mv15 z) (denotes_B0 z)

def eMv16 : EPoly 45 := EP_monomial 0 (.v 16)
noncomputable def pMv16 (z : Fin 45 → K) : K[X] := monomial 0 (z 16)
theorem denotes_Mv16 (z : Fin 45 → K) : EP_denotes eMv16 z (pMv16 z) := by
  simpa [eMv16, pMv16, Expr.eval] using (EP_monomial_denotes 0 (.v 16) z)

def eMm16 : EPoly 45 := EP_mul eMv16 eB1
noncomputable def pMm16 (z : Fin 45 → K) : K[X] := pMv16 z * pB1 z
theorem denotes_Mm16 (z : Fin 45 → K) : EP_denotes eMm16 z (pMm16 z) :=
  EP_mul_denotes (denotes_Mv16 z) (denotes_B1 z)

def eMv17 : EPoly 45 := EP_monomial 0 (.v 17)
noncomputable def pMv17 (z : Fin 45 → K) : K[X] := monomial 0 (z 17)
theorem denotes_Mv17 (z : Fin 45 → K) : EP_denotes eMv17 z (pMv17 z) := by
  simpa [eMv17, pMv17, Expr.eval] using (EP_monomial_denotes 0 (.v 17) z)

def eMm17 : EPoly 45 := EP_mul eMv17 eB2
noncomputable def pMm17 (z : Fin 45 → K) : K[X] := pMv17 z * pB2 z
theorem denotes_Mm17 (z : Fin 45 → K) : EP_denotes eMm17 z (pMm17 z) :=
  EP_mul_denotes (denotes_Mv17 z) (denotes_B2 z)

def eMv18 : EPoly 45 := EP_monomial 0 (.v 18)
noncomputable def pMv18 (z : Fin 45 → K) : K[X] := monomial 0 (z 18)
theorem denotes_Mv18 (z : Fin 45 → K) : EP_denotes eMv18 z (pMv18 z) := by
  simpa [eMv18, pMv18, Expr.eval] using (EP_monomial_denotes 0 (.v 18) z)

def eMm18 : EPoly 45 := EP_mul eMv18 eB3
noncomputable def pMm18 (z : Fin 45 → K) : K[X] := pMv18 z * pB3 z
theorem denotes_Mm18 (z : Fin 45 → K) : EP_denotes eMm18 z (pMm18 z) :=
  EP_mul_denotes (denotes_Mv18 z) (denotes_B3 z)

def eMv19 : EPoly 45 := EP_monomial 0 (.v 19)
noncomputable def pMv19 (z : Fin 45 → K) : K[X] := monomial 0 (z 19)
theorem denotes_Mv19 (z : Fin 45 → K) : EP_denotes eMv19 z (pMv19 z) := by
  simpa [eMv19, pMv19, Expr.eval] using (EP_monomial_denotes 0 (.v 19) z)

def eMm19 : EPoly 45 := EP_mul eMv19 eB4
noncomputable def pMm19 (z : Fin 45 → K) : K[X] := pMv19 z * pB4 z
theorem denotes_Mm19 (z : Fin 45 → K) : EP_denotes eMm19 z (pMm19 z) :=
  EP_mul_denotes (denotes_Mv19 z) (denotes_B4 z)

def eMv20 : EPoly 45 := EP_monomial 0 (.v 20)
noncomputable def pMv20 (z : Fin 45 → K) : K[X] := monomial 0 (z 20)
theorem denotes_Mv20 (z : Fin 45 → K) : EP_denotes eMv20 z (pMv20 z) := by
  simpa [eMv20, pMv20, Expr.eval] using (EP_monomial_denotes 0 (.v 20) z)

def eMm20 : EPoly 45 := EP_mul eMv20 eB5
noncomputable def pMm20 (z : Fin 45 → K) : K[X] := pMv20 z * pB5 z
theorem denotes_Mm20 (z : Fin 45 → K) : EP_denotes eMm20 z (pMm20 z) :=
  EP_mul_denotes (denotes_Mv20 z) (denotes_B5 z)

def eMsum1 : EPoly 45 := EP_add eMm15 eMm16
noncomputable def pMsum1 (z : Fin 45 → K) : K[X] := pMm15 z + pMm16 z
theorem denotes_Msum1 (z : Fin 45 → K) : EP_denotes eMsum1 z (pMsum1 z) :=
  EP_add_denotes (denotes_Mm15 z) (denotes_Mm16 z)

def eMsum2 : EPoly 45 := EP_add eMsum1 eMm17
noncomputable def pMsum2 (z : Fin 45 → K) : K[X] := pMsum1 z + pMm17 z
theorem denotes_Msum2 (z : Fin 45 → K) : EP_denotes eMsum2 z (pMsum2 z) :=
  EP_add_denotes (denotes_Msum1 z) (denotes_Mm17 z)

def eMsum3 : EPoly 45 := EP_add eMsum2 eMm18
noncomputable def pMsum3 (z : Fin 45 → K) : K[X] := pMsum2 z + pMm18 z
theorem denotes_Msum3 (z : Fin 45 → K) : EP_denotes eMsum3 z (pMsum3 z) :=
  EP_add_denotes (denotes_Msum2 z) (denotes_Mm18 z)

def eMsum4 : EPoly 45 := EP_add eMsum3 eMm19
noncomputable def pMsum4 (z : Fin 45 → K) : K[X] := pMsum3 z + pMm19 z
theorem denotes_Msum4 (z : Fin 45 → K) : EP_denotes eMsum4 z (pMsum4 z) :=
  EP_add_denotes (denotes_Msum3 z) (denotes_Mm19 z)

def eMsum5 : EPoly 45 := EP_add eMsum4 eMm20
noncomputable def pMsum5 (z : Fin 45 → K) : K[X] := pMsum4 z + pMm20 z
theorem denotes_Msum5 (z : Fin 45 → K) : EP_denotes eMsum5 z (pMsum5 z) :=
  EP_add_denotes (denotes_Msum4 z) (denotes_Mm20 z)

def eNv21 : EPoly 45 := EP_monomial 0 (.v 21)
noncomputable def pNv21 (z : Fin 45 → K) : K[X] := monomial 0 (z 21)
theorem denotes_Nv21 (z : Fin 45 → K) : EP_denotes eNv21 z (pNv21 z) := by
  simpa [eNv21, pNv21, Expr.eval] using (EP_monomial_denotes 0 (.v 21) z)

def eNm21 : EPoly 45 := EP_mul eNv21 eB0
noncomputable def pNm21 (z : Fin 45 → K) : K[X] := pNv21 z * pB0 z
theorem denotes_Nm21 (z : Fin 45 → K) : EP_denotes eNm21 z (pNm21 z) :=
  EP_mul_denotes (denotes_Nv21 z) (denotes_B0 z)

def eNv22 : EPoly 45 := EP_monomial 0 (.v 22)
noncomputable def pNv22 (z : Fin 45 → K) : K[X] := monomial 0 (z 22)
theorem denotes_Nv22 (z : Fin 45 → K) : EP_denotes eNv22 z (pNv22 z) := by
  simpa [eNv22, pNv22, Expr.eval] using (EP_monomial_denotes 0 (.v 22) z)

def eNm22 : EPoly 45 := EP_mul eNv22 eB1
noncomputable def pNm22 (z : Fin 45 → K) : K[X] := pNv22 z * pB1 z
theorem denotes_Nm22 (z : Fin 45 → K) : EP_denotes eNm22 z (pNm22 z) :=
  EP_mul_denotes (denotes_Nv22 z) (denotes_B1 z)

def eNv23 : EPoly 45 := EP_monomial 0 (.v 23)
noncomputable def pNv23 (z : Fin 45 → K) : K[X] := monomial 0 (z 23)
theorem denotes_Nv23 (z : Fin 45 → K) : EP_denotes eNv23 z (pNv23 z) := by
  simpa [eNv23, pNv23, Expr.eval] using (EP_monomial_denotes 0 (.v 23) z)

def eNm23 : EPoly 45 := EP_mul eNv23 eB2
noncomputable def pNm23 (z : Fin 45 → K) : K[X] := pNv23 z * pB2 z
theorem denotes_Nm23 (z : Fin 45 → K) : EP_denotes eNm23 z (pNm23 z) :=
  EP_mul_denotes (denotes_Nv23 z) (denotes_B2 z)

def eNv24 : EPoly 45 := EP_monomial 0 (.v 24)
noncomputable def pNv24 (z : Fin 45 → K) : K[X] := monomial 0 (z 24)
theorem denotes_Nv24 (z : Fin 45 → K) : EP_denotes eNv24 z (pNv24 z) := by
  simpa [eNv24, pNv24, Expr.eval] using (EP_monomial_denotes 0 (.v 24) z)

def eNm24 : EPoly 45 := EP_mul eNv24 eB3
noncomputable def pNm24 (z : Fin 45 → K) : K[X] := pNv24 z * pB3 z
theorem denotes_Nm24 (z : Fin 45 → K) : EP_denotes eNm24 z (pNm24 z) :=
  EP_mul_denotes (denotes_Nv24 z) (denotes_B3 z)

def eNv25 : EPoly 45 := EP_monomial 0 (.v 25)
noncomputable def pNv25 (z : Fin 45 → K) : K[X] := monomial 0 (z 25)
theorem denotes_Nv25 (z : Fin 45 → K) : EP_denotes eNv25 z (pNv25 z) := by
  simpa [eNv25, pNv25, Expr.eval] using (EP_monomial_denotes 0 (.v 25) z)

def eNm25 : EPoly 45 := EP_mul eNv25 eB4
noncomputable def pNm25 (z : Fin 45 → K) : K[X] := pNv25 z * pB4 z
theorem denotes_Nm25 (z : Fin 45 → K) : EP_denotes eNm25 z (pNm25 z) :=
  EP_mul_denotes (denotes_Nv25 z) (denotes_B4 z)

def eNv26 : EPoly 45 := EP_monomial 0 (.v 26)
noncomputable def pNv26 (z : Fin 45 → K) : K[X] := monomial 0 (z 26)
theorem denotes_Nv26 (z : Fin 45 → K) : EP_denotes eNv26 z (pNv26 z) := by
  simpa [eNv26, pNv26, Expr.eval] using (EP_monomial_denotes 0 (.v 26) z)

def eNm26 : EPoly 45 := EP_mul eNv26 eB5
noncomputable def pNm26 (z : Fin 45 → K) : K[X] := pNv26 z * pB5 z
theorem denotes_Nm26 (z : Fin 45 → K) : EP_denotes eNm26 z (pNm26 z) :=
  EP_mul_denotes (denotes_Nv26 z) (denotes_B5 z)

def eNsum1 : EPoly 45 := EP_add eNm21 eNm22
noncomputable def pNsum1 (z : Fin 45 → K) : K[X] := pNm21 z + pNm22 z
theorem denotes_Nsum1 (z : Fin 45 → K) : EP_denotes eNsum1 z (pNsum1 z) :=
  EP_add_denotes (denotes_Nm21 z) (denotes_Nm22 z)

def eNsum2 : EPoly 45 := EP_add eNsum1 eNm23
noncomputable def pNsum2 (z : Fin 45 → K) : K[X] := pNsum1 z + pNm23 z
theorem denotes_Nsum2 (z : Fin 45 → K) : EP_denotes eNsum2 z (pNsum2 z) :=
  EP_add_denotes (denotes_Nsum1 z) (denotes_Nm23 z)

def eNsum3 : EPoly 45 := EP_add eNsum2 eNm24
noncomputable def pNsum3 (z : Fin 45 → K) : K[X] := pNsum2 z + pNm24 z
theorem denotes_Nsum3 (z : Fin 45 → K) : EP_denotes eNsum3 z (pNsum3 z) :=
  EP_add_denotes (denotes_Nsum2 z) (denotes_Nm24 z)

def eNsum4 : EPoly 45 := EP_add eNsum3 eNm25
noncomputable def pNsum4 (z : Fin 45 → K) : K[X] := pNsum3 z + pNm25 z
theorem denotes_Nsum4 (z : Fin 45 → K) : EP_denotes eNsum4 z (pNsum4 z) :=
  EP_add_denotes (denotes_Nsum3 z) (denotes_Nm25 z)

def eNsum5 : EPoly 45 := EP_add eNsum4 eNm26
noncomputable def pNsum5 (z : Fin 45 → K) : K[X] := pNsum4 z + pNm26 z
theorem denotes_Nsum5 (z : Fin 45 → K) : EP_denotes eNsum5 z (pNsum5 z) :=
  EP_add_denotes (denotes_Nsum4 z) (denotes_Nm26 z)

def eFVv27 : EPoly 45 := EP_monomial 0 (.v 27)
noncomputable def pFVv27 (z : Fin 45 → K) : K[X] := monomial 0 (z 27)
theorem denotes_FVv27 (z : Fin 45 → K) : EP_denotes eFVv27 z (pFVv27 z) := by
  simpa [eFVv27, pFVv27, Expr.eval] using (EP_monomial_denotes 0 (.v 27) z)

def eFVm27 : EPoly 45 := EP_mul eFVv27 eT
noncomputable def pFVm27 (z : Fin 45 → K) : K[X] := pFVv27 z * pT z
theorem denotes_FVm27 (z : Fin 45 → K) : EP_denotes eFVm27 z (pFVm27 z) :=
  EP_mul_denotes (denotes_FVv27 z) (denotes_T z)

def eFVv28 : EPoly 45 := EP_monomial 0 (.v 28)
noncomputable def pFVv28 (z : Fin 45 → K) : K[X] := monomial 0 (z 28)
theorem denotes_FVv28 (z : Fin 45 → K) : EP_denotes eFVv28 z (pFVv28 z) := by
  simpa [eFVv28, pFVv28, Expr.eval] using (EP_monomial_denotes 0 (.v 28) z)

def eFVm28 : EPoly 45 := EP_mul eFVv28 eHsum6
noncomputable def pFVm28 (z : Fin 45 → K) : K[X] := pFVv28 z * pHsum6 z
theorem denotes_FVm28 (z : Fin 45 → K) : EP_denotes eFVm28 z (pFVm28 z) :=
  EP_mul_denotes (denotes_FVv28 z) (denotes_Hsum6 z)

def eFVv29 : EPoly 45 := EP_monomial 0 (.v 29)
noncomputable def pFVv29 (z : Fin 45 → K) : K[X] := monomial 0 (z 29)
theorem denotes_FVv29 (z : Fin 45 → K) : EP_denotes eFVv29 z (pFVv29 z) := by
  simpa [eFVv29, pFVv29, Expr.eval] using (EP_monomial_denotes 0 (.v 29) z)

def eFVm29 : EPoly 45 := EP_mul eFVv29 eLsum2
noncomputable def pFVm29 (z : Fin 45 → K) : K[X] := pFVv29 z * pLsum2 z
theorem denotes_FVm29 (z : Fin 45 → K) : EP_denotes eFVm29 z (pFVm29 z) :=
  EP_mul_denotes (denotes_FVv29 z) (denotes_Lsum2 z)

def eFVv30 : EPoly 45 := EP_monomial 0 (.v 30)
noncomputable def pFVv30 (z : Fin 45 → K) : K[X] := monomial 0 (z 30)
theorem denotes_FVv30 (z : Fin 45 → K) : EP_denotes eFVv30 z (pFVv30 z) := by
  simpa [eFVv30, pFVv30, Expr.eval] using (EP_monomial_denotes 0 (.v 30) z)

def eFVm30 : EPoly 45 := EP_mul eFVv30 eX2
noncomputable def pFVm30 (z : Fin 45 → K) : K[X] := pFVv30 z * pX2 z
theorem denotes_FVm30 (z : Fin 45 → K) : EP_denotes eFVm30 z (pFVm30 z) :=
  EP_mul_denotes (denotes_FVv30 z) (denotes_X2 z)

def eFVv31 : EPoly 45 := EP_monomial 0 (.v 31)
noncomputable def pFVv31 (z : Fin 45 → K) : K[X] := monomial 0 (z 31)
theorem denotes_FVv31 (z : Fin 45 → K) : EP_denotes eFVv31 z (pFVv31 z) := by
  simpa [eFVv31, pFVv31, Expr.eval] using (EP_monomial_denotes 0 (.v 31) z)

def eFVm31 : EPoly 45 := EP_mul eFVv31 eX1
noncomputable def pFVm31 (z : Fin 45 → K) : K[X] := pFVv31 z * pX1 z
theorem denotes_FVm31 (z : Fin 45 → K) : EP_denotes eFVm31 z (pFVm31 z) :=
  EP_mul_denotes (denotes_FVv31 z) (denotes_X1 z)

def eFVv32 : EPoly 45 := EP_monomial 0 (.v 32)
noncomputable def pFVv32 (z : Fin 45 → K) : K[X] := monomial 0 (z 32)
theorem denotes_FVv32 (z : Fin 45 → K) : EP_denotes eFVv32 z (pFVv32 z) := by
  simpa [eFVv32, pFVv32, Expr.eval] using (EP_monomial_denotes 0 (.v 32) z)

def eFVm32 : EPoly 45 := EP_mul eFVv32 eX0
noncomputable def pFVm32 (z : Fin 45 → K) : K[X] := pFVv32 z * pX0 z
theorem denotes_FVm32 (z : Fin 45 → K) : EP_denotes eFVm32 z (pFVm32 z) :=
  EP_mul_denotes (denotes_FVv32 z) (denotes_X0 z)

def eFVsum1 : EPoly 45 := EP_add eFVm27 eFVm28
noncomputable def pFVsum1 (z : Fin 45 → K) : K[X] := pFVm27 z + pFVm28 z
theorem denotes_FVsum1 (z : Fin 45 → K) : EP_denotes eFVsum1 z (pFVsum1 z) :=
  EP_add_denotes (denotes_FVm27 z) (denotes_FVm28 z)

def eFVsum2 : EPoly 45 := EP_add eFVsum1 eFVm29
noncomputable def pFVsum2 (z : Fin 45 → K) : K[X] := pFVsum1 z + pFVm29 z
theorem denotes_FVsum2 (z : Fin 45 → K) : EP_denotes eFVsum2 z (pFVsum2 z) :=
  EP_add_denotes (denotes_FVsum1 z) (denotes_FVm29 z)

def eFVsum3 : EPoly 45 := EP_add eFVsum2 eFVm30
noncomputable def pFVsum3 (z : Fin 45 → K) : K[X] := pFVsum2 z + pFVm30 z
theorem denotes_FVsum3 (z : Fin 45 → K) : EP_denotes eFVsum3 z (pFVsum3 z) :=
  EP_add_denotes (denotes_FVsum2 z) (denotes_FVm30 z)

def eFVsum4 : EPoly 45 := EP_add eFVsum3 eFVm31
noncomputable def pFVsum4 (z : Fin 45 → K) : K[X] := pFVsum3 z + pFVm31 z
theorem denotes_FVsum4 (z : Fin 45 → K) : EP_denotes eFVsum4 z (pFVsum4 z) :=
  EP_add_denotes (denotes_FVsum3 z) (denotes_FVm31 z)

def eFVsum5 : EPoly 45 := EP_add eFVsum4 eFVm32
noncomputable def pFVsum5 (z : Fin 45 → K) : K[X] := pFVsum4 z + pFVm32 z
theorem denotes_FVsum5 (z : Fin 45 → K) : EP_denotes eFVsum5 z (pFVsum5 z) :=
  EP_add_denotes (denotes_FVsum4 z) (denotes_FVm32 z)

def eGVv33 : EPoly 45 := EP_monomial 0 (.v 33)
noncomputable def pGVv33 (z : Fin 45 → K) : K[X] := monomial 0 (z 33)
theorem denotes_GVv33 (z : Fin 45 → K) : EP_denotes eGVv33 z (pGVv33 z) := by
  simpa [eGVv33, pGVv33, Expr.eval] using (EP_monomial_denotes 0 (.v 33) z)

def eGVm33 : EPoly 45 := EP_mul eGVv33 eT
noncomputable def pGVm33 (z : Fin 45 → K) : K[X] := pGVv33 z * pT z
theorem denotes_GVm33 (z : Fin 45 → K) : EP_denotes eGVm33 z (pGVm33 z) :=
  EP_mul_denotes (denotes_GVv33 z) (denotes_T z)

def eGVv34 : EPoly 45 := EP_monomial 0 (.v 34)
noncomputable def pGVv34 (z : Fin 45 → K) : K[X] := monomial 0 (z 34)
theorem denotes_GVv34 (z : Fin 45 → K) : EP_denotes eGVv34 z (pGVv34 z) := by
  simpa [eGVv34, pGVv34, Expr.eval] using (EP_monomial_denotes 0 (.v 34) z)

def eGVm34 : EPoly 45 := EP_mul eGVv34 eHsum6
noncomputable def pGVm34 (z : Fin 45 → K) : K[X] := pGVv34 z * pHsum6 z
theorem denotes_GVm34 (z : Fin 45 → K) : EP_denotes eGVm34 z (pGVm34 z) :=
  EP_mul_denotes (denotes_GVv34 z) (denotes_Hsum6 z)

def eGVv35 : EPoly 45 := EP_monomial 0 (.v 35)
noncomputable def pGVv35 (z : Fin 45 → K) : K[X] := monomial 0 (z 35)
theorem denotes_GVv35 (z : Fin 45 → K) : EP_denotes eGVv35 z (pGVv35 z) := by
  simpa [eGVv35, pGVv35, Expr.eval] using (EP_monomial_denotes 0 (.v 35) z)

def eGVm35 : EPoly 45 := EP_mul eGVv35 eLsum2
noncomputable def pGVm35 (z : Fin 45 → K) : K[X] := pGVv35 z * pLsum2 z
theorem denotes_GVm35 (z : Fin 45 → K) : EP_denotes eGVm35 z (pGVm35 z) :=
  EP_mul_denotes (denotes_GVv35 z) (denotes_Lsum2 z)

def eGVv36 : EPoly 45 := EP_monomial 0 (.v 36)
noncomputable def pGVv36 (z : Fin 45 → K) : K[X] := monomial 0 (z 36)
theorem denotes_GVv36 (z : Fin 45 → K) : EP_denotes eGVv36 z (pGVv36 z) := by
  simpa [eGVv36, pGVv36, Expr.eval] using (EP_monomial_denotes 0 (.v 36) z)

def eGVm36 : EPoly 45 := EP_mul eGVv36 eX2
noncomputable def pGVm36 (z : Fin 45 → K) : K[X] := pGVv36 z * pX2 z
theorem denotes_GVm36 (z : Fin 45 → K) : EP_denotes eGVm36 z (pGVm36 z) :=
  EP_mul_denotes (denotes_GVv36 z) (denotes_X2 z)

def eGVv37 : EPoly 45 := EP_monomial 0 (.v 37)
noncomputable def pGVv37 (z : Fin 45 → K) : K[X] := monomial 0 (z 37)
theorem denotes_GVv37 (z : Fin 45 → K) : EP_denotes eGVv37 z (pGVv37 z) := by
  simpa [eGVv37, pGVv37, Expr.eval] using (EP_monomial_denotes 0 (.v 37) z)

def eGVm37 : EPoly 45 := EP_mul eGVv37 eX1
noncomputable def pGVm37 (z : Fin 45 → K) : K[X] := pGVv37 z * pX1 z
theorem denotes_GVm37 (z : Fin 45 → K) : EP_denotes eGVm37 z (pGVm37 z) :=
  EP_mul_denotes (denotes_GVv37 z) (denotes_X1 z)

def eGVv38 : EPoly 45 := EP_monomial 0 (.v 38)
noncomputable def pGVv38 (z : Fin 45 → K) : K[X] := monomial 0 (z 38)
theorem denotes_GVv38 (z : Fin 45 → K) : EP_denotes eGVv38 z (pGVv38 z) := by
  simpa [eGVv38, pGVv38, Expr.eval] using (EP_monomial_denotes 0 (.v 38) z)

def eGVm38 : EPoly 45 := EP_mul eGVv38 eX0
noncomputable def pGVm38 (z : Fin 45 → K) : K[X] := pGVv38 z * pX0 z
theorem denotes_GVm38 (z : Fin 45 → K) : EP_denotes eGVm38 z (pGVm38 z) :=
  EP_mul_denotes (denotes_GVv38 z) (denotes_X0 z)

def eGVsum1 : EPoly 45 := EP_add eGVm33 eGVm34
noncomputable def pGVsum1 (z : Fin 45 → K) : K[X] := pGVm33 z + pGVm34 z
theorem denotes_GVsum1 (z : Fin 45 → K) : EP_denotes eGVsum1 z (pGVsum1 z) :=
  EP_add_denotes (denotes_GVm33 z) (denotes_GVm34 z)

def eGVsum2 : EPoly 45 := EP_add eGVsum1 eGVm35
noncomputable def pGVsum2 (z : Fin 45 → K) : K[X] := pGVsum1 z + pGVm35 z
theorem denotes_GVsum2 (z : Fin 45 → K) : EP_denotes eGVsum2 z (pGVsum2 z) :=
  EP_add_denotes (denotes_GVsum1 z) (denotes_GVm35 z)

def eGVsum3 : EPoly 45 := EP_add eGVsum2 eGVm36
noncomputable def pGVsum3 (z : Fin 45 → K) : K[X] := pGVsum2 z + pGVm36 z
theorem denotes_GVsum3 (z : Fin 45 → K) : EP_denotes eGVsum3 z (pGVsum3 z) :=
  EP_add_denotes (denotes_GVsum2 z) (denotes_GVm36 z)

def eGVsum4 : EPoly 45 := EP_add eGVsum3 eGVm37
noncomputable def pGVsum4 (z : Fin 45 → K) : K[X] := pGVsum3 z + pGVm37 z
theorem denotes_GVsum4 (z : Fin 45 → K) : EP_denotes eGVsum4 z (pGVsum4 z) :=
  EP_add_denotes (denotes_GVsum3 z) (denotes_GVm37 z)

def eGVsum5 : EPoly 45 := EP_add eGVsum4 eGVm38
noncomputable def pGVsum5 (z : Fin 45 → K) : K[X] := pGVsum4 z + pGVm38 z
theorem denotes_GVsum5 (z : Fin 45 → K) : EP_denotes eGVsum5 z (pGVsum5 z) :=
  EP_add_denotes (denotes_GVsum4 z) (denotes_GVm38 z)

def eYVv39 : EPoly 45 := EP_monomial 0 (.v 39)
noncomputable def pYVv39 (z : Fin 45 → K) : K[X] := monomial 0 (z 39)
theorem denotes_YVv39 (z : Fin 45 → K) : EP_denotes eYVv39 z (pYVv39 z) := by
  simpa [eYVv39, pYVv39, Expr.eval] using (EP_monomial_denotes 0 (.v 39) z)

def eYVm39 : EPoly 45 := EP_mul eYVv39 eT
noncomputable def pYVm39 (z : Fin 45 → K) : K[X] := pYVv39 z * pT z
theorem denotes_YVm39 (z : Fin 45 → K) : EP_denotes eYVm39 z (pYVm39 z) :=
  EP_mul_denotes (denotes_YVv39 z) (denotes_T z)

def eYVv40 : EPoly 45 := EP_monomial 0 (.v 40)
noncomputable def pYVv40 (z : Fin 45 → K) : K[X] := monomial 0 (z 40)
theorem denotes_YVv40 (z : Fin 45 → K) : EP_denotes eYVv40 z (pYVv40 z) := by
  simpa [eYVv40, pYVv40, Expr.eval] using (EP_monomial_denotes 0 (.v 40) z)

def eYVm40 : EPoly 45 := EP_mul eYVv40 eHsum6
noncomputable def pYVm40 (z : Fin 45 → K) : K[X] := pYVv40 z * pHsum6 z
theorem denotes_YVm40 (z : Fin 45 → K) : EP_denotes eYVm40 z (pYVm40 z) :=
  EP_mul_denotes (denotes_YVv40 z) (denotes_Hsum6 z)

def eYVv41 : EPoly 45 := EP_monomial 0 (.v 41)
noncomputable def pYVv41 (z : Fin 45 → K) : K[X] := monomial 0 (z 41)
theorem denotes_YVv41 (z : Fin 45 → K) : EP_denotes eYVv41 z (pYVv41 z) := by
  simpa [eYVv41, pYVv41, Expr.eval] using (EP_monomial_denotes 0 (.v 41) z)

def eYVm41 : EPoly 45 := EP_mul eYVv41 eLsum2
noncomputable def pYVm41 (z : Fin 45 → K) : K[X] := pYVv41 z * pLsum2 z
theorem denotes_YVm41 (z : Fin 45 → K) : EP_denotes eYVm41 z (pYVm41 z) :=
  EP_mul_denotes (denotes_YVv41 z) (denotes_Lsum2 z)

def eYVv42 : EPoly 45 := EP_monomial 0 (.v 42)
noncomputable def pYVv42 (z : Fin 45 → K) : K[X] := monomial 0 (z 42)
theorem denotes_YVv42 (z : Fin 45 → K) : EP_denotes eYVv42 z (pYVv42 z) := by
  simpa [eYVv42, pYVv42, Expr.eval] using (EP_monomial_denotes 0 (.v 42) z)

def eYVm42 : EPoly 45 := EP_mul eYVv42 eX2
noncomputable def pYVm42 (z : Fin 45 → K) : K[X] := pYVv42 z * pX2 z
theorem denotes_YVm42 (z : Fin 45 → K) : EP_denotes eYVm42 z (pYVm42 z) :=
  EP_mul_denotes (denotes_YVv42 z) (denotes_X2 z)

def eYVv43 : EPoly 45 := EP_monomial 0 (.v 43)
noncomputable def pYVv43 (z : Fin 45 → K) : K[X] := monomial 0 (z 43)
theorem denotes_YVv43 (z : Fin 45 → K) : EP_denotes eYVv43 z (pYVv43 z) := by
  simpa [eYVv43, pYVv43, Expr.eval] using (EP_monomial_denotes 0 (.v 43) z)

def eYVm43 : EPoly 45 := EP_mul eYVv43 eX1
noncomputable def pYVm43 (z : Fin 45 → K) : K[X] := pYVv43 z * pX1 z
theorem denotes_YVm43 (z : Fin 45 → K) : EP_denotes eYVm43 z (pYVm43 z) :=
  EP_mul_denotes (denotes_YVv43 z) (denotes_X1 z)

def eYVv44 : EPoly 45 := EP_monomial 0 (.v 44)
noncomputable def pYVv44 (z : Fin 45 → K) : K[X] := monomial 0 (z 44)
theorem denotes_YVv44 (z : Fin 45 → K) : EP_denotes eYVv44 z (pYVv44 z) := by
  simpa [eYVv44, pYVv44, Expr.eval] using (EP_monomial_denotes 0 (.v 44) z)

def eYVm44 : EPoly 45 := EP_mul eYVv44 eX0
noncomputable def pYVm44 (z : Fin 45 → K) : K[X] := pYVv44 z * pX0 z
theorem denotes_YVm44 (z : Fin 45 → K) : EP_denotes eYVm44 z (pYVm44 z) :=
  EP_mul_denotes (denotes_YVv44 z) (denotes_X0 z)

def eYVsum1 : EPoly 45 := EP_add eYVm39 eYVm40
noncomputable def pYVsum1 (z : Fin 45 → K) : K[X] := pYVm39 z + pYVm40 z
theorem denotes_YVsum1 (z : Fin 45 → K) : EP_denotes eYVsum1 z (pYVsum1 z) :=
  EP_add_denotes (denotes_YVm39 z) (denotes_YVm40 z)

def eYVsum2 : EPoly 45 := EP_add eYVsum1 eYVm41
noncomputable def pYVsum2 (z : Fin 45 → K) : K[X] := pYVsum1 z + pYVm41 z
theorem denotes_YVsum2 (z : Fin 45 → K) : EP_denotes eYVsum2 z (pYVsum2 z) :=
  EP_add_denotes (denotes_YVsum1 z) (denotes_YVm41 z)

def eYVsum3 : EPoly 45 := EP_add eYVsum2 eYVm42
noncomputable def pYVsum3 (z : Fin 45 → K) : K[X] := pYVsum2 z + pYVm42 z
theorem denotes_YVsum3 (z : Fin 45 → K) : EP_denotes eYVsum3 z (pYVsum3 z) :=
  EP_add_denotes (denotes_YVsum2 z) (denotes_YVm42 z)

def eYVsum4 : EPoly 45 := EP_add eYVsum3 eYVm43
noncomputable def pYVsum4 (z : Fin 45 → K) : K[X] := pYVsum3 z + pYVm43 z
theorem denotes_YVsum4 (z : Fin 45 → K) : EP_denotes eYVsum4 z (pYVsum4 z) :=
  EP_add_denotes (denotes_YVsum3 z) (denotes_YVm43 z)

def eYVsum5 : EPoly 45 := EP_add eYVsum4 eYVm44
noncomputable def pYVsum5 (z : Fin 45 → K) : K[X] := pYVsum4 z + pYVm44 z
theorem denotes_YVsum5 (z : Fin 45 → K) : EP_denotes eYVsum5 z (pYVsum5 z) :=
  EP_add_denotes (denotes_YVsum4 z) (denotes_YVm44 z)

def eTT : EPoly 45 := EP_mul eT eT
noncomputable def pTT (z : Fin 45 → K) : K[X] := pT z * pT z
theorem denotes_TT (z : Fin 45 → K) : EP_denotes eTT z (pTT z) :=
  EP_mul_denotes (denotes_T z) (denotes_T z)

def eTP : EPoly 45 := EP_mul eT ePsum3
noncomputable def pTP (z : Fin 45 → K) : K[X] := pT z * pPsum3 z
theorem denotes_TP (z : Fin 45 → K) : EP_denotes eTP z (pTP z) :=
  EP_mul_denotes (denotes_T z) (denotes_Psum3 z)

def eFsum1 : EPoly 45 := EP_add eTT eTP
noncomputable def pFsum1 (z : Fin 45 → K) : K[X] := pTT z + pTP z
theorem denotes_Fsum1 (z : Fin 45 → K) : EP_denotes eFsum1 z (pFsum1 z) :=
  EP_add_denotes (denotes_TT z) (denotes_TP z)

def eFsum2 : EPoly 45 := EP_add eFsum1 eMsum5
noncomputable def pFsum2 (z : Fin 45 → K) : K[X] := pFsum1 z + pMsum5 z
theorem denotes_Fsum2 (z : Fin 45 → K) : EP_denotes eFsum2 z (pFsum2 z) :=
  EP_add_denotes (denotes_Fsum1 z) (denotes_Msum5 z)

def eFsum3 : EPoly 45 := EP_add eFsum2 eFVsum5
noncomputable def pFsum3 (z : Fin 45 → K) : K[X] := pFsum2 z + pFVsum5 z
theorem denotes_Fsum3 (z : Fin 45 → K) : EP_denotes eFsum3 z (pFsum3 z) :=
  EP_add_denotes (denotes_Fsum2 z) (denotes_FVsum5 z)

def eTW : EPoly 45 := EP_mul eT eWplus
noncomputable def pTW (z : Fin 45 → K) : K[X] := pT z * pWplus z
theorem denotes_TW (z : Fin 45 → K) : EP_denotes eTW z (pTW z) :=
  EP_mul_denotes (denotes_T z) (denotes_Wplus z)

def eGsum1 : EPoly 45 := EP_add eTW eNsum5
noncomputable def pGsum1 (z : Fin 45 → K) : K[X] := pTW z + pNsum5 z
theorem denotes_Gsum1 (z : Fin 45 → K) : EP_denotes eGsum1 z (pGsum1 z) :=
  EP_add_denotes (denotes_TW z) (denotes_Nsum5 z)

def eGsum2 : EPoly 45 := EP_add eGsum1 eGVsum5
noncomputable def pGsum2 (z : Fin 45 → K) : K[X] := pGsum1 z + pGVsum5 z
theorem denotes_Gsum2 (z : Fin 45 → K) : EP_denotes eGsum2 z (pGsum2 z) :=
  EP_add_denotes (denotes_Gsum1 z) (denotes_GVsum5 z)

def eFG : EPoly 45 := EP_mul eFsum3 eGsum2
noncomputable def pFG (z : Fin 45 → K) : K[X] := pFsum3 z * pGsum2 z
theorem denotes_FG (z : Fin 45 → K) : EP_denotes eFG z (pFG z) :=
  EP_mul_denotes (denotes_Fsum3 z) (denotes_Gsum2 z)

def eYout : EPoly 45 := EP_add eFG eYVsum5
noncomputable def pYout (z : Fin 45 → K) : K[X] := pFG z + pYVsum5 z
theorem denotes_Yout (z : Fin 45 → K) : EP_denotes eYout z (pYout z) :=
  EP_add_denotes (denotes_FG z) (denotes_YVsum5 z)


theorem actualWeakOutput_directional (z w : Fin 45 → ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (pYout (fun i => z i + t*w i)).coeff k)
      ((eYout k).jet z w) 0 := by
  convert (eYout k).hasDerivAt_real z w using 1
  funext t
  exact (denotes_Yout (fun i => z i + t*w i) k).symm

#print axioms denotes_Yout
#print axioms actualWeakOutput_directional
end Chapter10.WeakJacobian.Paper
