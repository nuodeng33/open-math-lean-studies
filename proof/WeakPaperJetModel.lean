module

public import WeakPaperModel
public import CoefficientJet

@[expose] public section
namespace Chapter10.WeakJacobian.Paper
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option linter.unusedSectionVars false
noncomputable def dX0 (_z _w : Fin 45 → K) : K[X] := monomial 0 (0)
theorem jetDenotes_X0 (z w : Fin 45 → K) : EP_jetDenotes eX0 z w (dX0 z w) := by
  simpa [eX0, dX0, Expr.jet] using (EP_monomial_jetDenotes 0 (.c 1) z w)

noncomputable def dX1 (_z _w : Fin 45 → K) : K[X] := monomial 1 (0)
theorem jetDenotes_X1 (z w : Fin 45 → K) : EP_jetDenotes eX1 z w (dX1 z w) := by
  simpa [eX1, dX1, Expr.jet] using (EP_monomial_jetDenotes 1 (.c 1) z w)

noncomputable def dX2 (_z _w : Fin 45 → K) : K[X] := monomial 2 (0)
theorem jetDenotes_X2 (z w : Fin 45 → K) : EP_jetDenotes eX2 z w (dX2 z w) := by
  simpa [eX2, dX2, Expr.jet] using (EP_monomial_jetDenotes 2 (.c 1) z w)

noncomputable def dX4 (_z _w : Fin 45 → K) : K[X] := monomial 4 (0)
theorem jetDenotes_X4 (z w : Fin 45 → K) : EP_jetDenotes eX4 z w (dX4 z w) := by
  simpa [eX4, dX4, Expr.jet] using (EP_monomial_jetDenotes 4 (.c 1) z w)

noncomputable def dX8 (_z _w : Fin 45 → K) : K[X] := monomial 8 (0)
theorem jetDenotes_X8 (z w : Fin 45 → K) : EP_jetDenotes eX8 z w (dX8 z w) := by
  simpa [eX8, dX8, Expr.jet] using (EP_monomial_jetDenotes 8 (.c 1) z w)

noncomputable def dH6 (_z w : Fin 45 → K) : K[X] := monomial 6 (w 2)
theorem jetDenotes_H6 (z w : Fin 45 → K) : EP_jetDenotes eH6 z w (dH6 z w) := by
  simpa [eH6, dH6, Expr.jet] using (EP_monomial_jetDenotes 6 (.v 2) z w)

noncomputable def dH5 (_z w : Fin 45 → K) : K[X] := monomial 5 (w 3)
theorem jetDenotes_H5 (z w : Fin 45 → K) : EP_jetDenotes eH5 z w (dH5 z w) := by
  simpa [eH5, dH5, Expr.jet] using (EP_monomial_jetDenotes 5 (.v 3) z w)

noncomputable def dH4 (_z w : Fin 45 → K) : K[X] := monomial 4 (w 4)
theorem jetDenotes_H4 (z w : Fin 45 → K) : EP_jetDenotes eH4 z w (dH4 z w) := by
  simpa [eH4, dH4, Expr.jet] using (EP_monomial_jetDenotes 4 (.v 4) z w)

noncomputable def dH3 (_z w : Fin 45 → K) : K[X] := monomial 3 (w 5)
theorem jetDenotes_H3 (z w : Fin 45 → K) : EP_jetDenotes eH3 z w (dH3 z w) := by
  simpa [eH3, dH3, Expr.jet] using (EP_monomial_jetDenotes 3 (.v 5) z w)

noncomputable def dH2 (_z w : Fin 45 → K) : K[X] := monomial 2 (w 6)
theorem jetDenotes_H2 (z w : Fin 45 → K) : EP_jetDenotes eH2 z w (dH2 z w) := by
  simpa [eH2, dH2, Expr.jet] using (EP_monomial_jetDenotes 2 (.v 6) z w)

noncomputable def dH1 (_z w : Fin 45 → K) : K[X] := monomial 1 (w 7)
theorem jetDenotes_H1 (z w : Fin 45 → K) : EP_jetDenotes eH1 z w (dH1 z w) := by
  simpa [eH1, dH1, Expr.jet] using (EP_monomial_jetDenotes 1 (.v 7) z w)

noncomputable def dHsum1 (z w : Fin 45 → K) : K[X] := dX8 z w + dH6 z w
theorem jetDenotes_Hsum1 (z w : Fin 45 → K) : EP_jetDenotes eHsum1 z w (dHsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_X8 z w) (jetDenotes_H6 z w)

noncomputable def dHsum2 (z w : Fin 45 → K) : K[X] := dHsum1 z w + dH5 z w
theorem jetDenotes_Hsum2 (z w : Fin 45 → K) : EP_jetDenotes eHsum2 z w (dHsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Hsum1 z w) (jetDenotes_H5 z w)

noncomputable def dHsum3 (z w : Fin 45 → K) : K[X] := dHsum2 z w + dH4 z w
theorem jetDenotes_Hsum3 (z w : Fin 45 → K) : EP_jetDenotes eHsum3 z w (dHsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_Hsum2 z w) (jetDenotes_H4 z w)

noncomputable def dHsum4 (z w : Fin 45 → K) : K[X] := dHsum3 z w + dH3 z w
theorem jetDenotes_Hsum4 (z w : Fin 45 → K) : EP_jetDenotes eHsum4 z w (dHsum4 z w) :=
  EP_add_jetDenotes (jetDenotes_Hsum3 z w) (jetDenotes_H3 z w)

noncomputable def dHsum5 (z w : Fin 45 → K) : K[X] := dHsum4 z w + dH2 z w
theorem jetDenotes_Hsum5 (z w : Fin 45 → K) : EP_jetDenotes eHsum5 z w (dHsum5 z w) :=
  EP_add_jetDenotes (jetDenotes_Hsum4 z w) (jetDenotes_H2 z w)

noncomputable def dHsum6 (z w : Fin 45 → K) : K[X] := dHsum5 z w + dH1 z w
theorem jetDenotes_Hsum6 (z w : Fin 45 → K) : EP_jetDenotes eHsum6 z w (dHsum6 z w) :=
  EP_add_jetDenotes (jetDenotes_Hsum5 z w) (jetDenotes_H1 z w)

noncomputable def dL2 (_z w : Fin 45 → K) : K[X] := monomial 2 (w 0)
theorem jetDenotes_L2 (z w : Fin 45 → K) : EP_jetDenotes eL2 z w (dL2 z w) := by
  simpa [eL2, dL2, Expr.jet] using (EP_monomial_jetDenotes 2 (.v 0) z w)

noncomputable def dL1 (_z w : Fin 45 → K) : K[X] := monomial 1 (w 1)
theorem jetDenotes_L1 (z w : Fin 45 → K) : EP_jetDenotes eL1 z w (dL1 z w) := by
  simpa [eL1, dL1, Expr.jet] using (EP_monomial_jetDenotes 1 (.v 1) z w)

noncomputable def dLsum1 (z w : Fin 45 → K) : K[X] := dX4 z w + dL2 z w
theorem jetDenotes_Lsum1 (z w : Fin 45 → K) : EP_jetDenotes eLsum1 z w (dLsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_X4 z w) (jetDenotes_L2 z w)

noncomputable def dLsum2 (z w : Fin 45 → K) : K[X] := dLsum1 z w + dL1 z w
theorem jetDenotes_Lsum2 (z w : Fin 45 → K) : EP_jetDenotes eLsum2 z w (dLsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Lsum1 z w) (jetDenotes_L1 z w)

noncomputable def dT (z w : Fin 45 → K) : K[X] := dHsum6 z w * pLsum2 z + pHsum6 z * dLsum2 z w
theorem jetDenotes_T (z w : Fin 45 → K) : EP_jetDenotes eT z w (dT z w) :=
  EP_mul_jetDenotes (denotes_Hsum6 z) (denotes_Lsum2 z) (jetDenotes_Hsum6 z w) (jetDenotes_Lsum2 z w)

noncomputable def dB0 (z w : Fin 45 → K) : K[X] := dHsum6 z w * pHsum6 z + pHsum6 z * dHsum6 z w
theorem jetDenotes_B0 (z w : Fin 45 → K) : EP_jetDenotes eB0 z w (dB0 z w) :=
  EP_mul_jetDenotes (denotes_Hsum6 z) (denotes_Hsum6 z) (jetDenotes_Hsum6 z w) (jetDenotes_Hsum6 z w)

noncomputable def dB1 (z w : Fin 45 → K) : K[X] := dHsum6 z w * pX2 z + pHsum6 z * dX2 z w
theorem jetDenotes_B1 (z w : Fin 45 → K) : EP_jetDenotes eB1 z w (dB1 z w) :=
  EP_mul_jetDenotes (denotes_Hsum6 z) (denotes_X2 z) (jetDenotes_Hsum6 z w) (jetDenotes_X2 z w)

noncomputable def dB2 (z w : Fin 45 → K) : K[X] := dHsum6 z w * pX1 z + pHsum6 z * dX1 z w
theorem jetDenotes_B2 (z w : Fin 45 → K) : EP_jetDenotes eB2 z w (dB2 z w) :=
  EP_mul_jetDenotes (denotes_Hsum6 z) (denotes_X1 z) (jetDenotes_Hsum6 z w) (jetDenotes_X1 z w)

noncomputable def dB3 (z w : Fin 45 → K) : K[X] := dLsum2 z w * pX2 z + pLsum2 z * dX2 z w
theorem jetDenotes_B3 (z w : Fin 45 → K) : EP_jetDenotes eB3 z w (dB3 z w) :=
  EP_mul_jetDenotes (denotes_Lsum2 z) (denotes_X2 z) (jetDenotes_Lsum2 z w) (jetDenotes_X2 z w)

noncomputable def dB4 (z w : Fin 45 → K) : K[X] := dLsum2 z w * pX1 z + pLsum2 z * dX1 z w
theorem jetDenotes_B4 (z w : Fin 45 → K) : EP_jetDenotes eB4 z w (dB4 z w) :=
  EP_mul_jetDenotes (denotes_Lsum2 z) (denotes_X1 z) (jetDenotes_Lsum2 z w) (jetDenotes_X1 z w)

noncomputable def dB5 (_z _w : Fin 45 → K) : K[X] := monomial 3 (0)
theorem jetDenotes_B5 (z w : Fin 45 → K) : EP_jetDenotes eB5 z w (dB5 z w) := by
  simpa [eB5, dB5, Expr.jet] using (EP_monomial_jetDenotes 3 (.c 1) z w)

noncomputable def dPv8 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 8)
theorem jetDenotes_Pv8 (z w : Fin 45 → K) : EP_jetDenotes ePv8 z w (dPv8 z w) := by
  simpa [ePv8, dPv8, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 8) z w)

noncomputable def dPm8 (z w : Fin 45 → K) : K[X] := dPv8 z w * pHsum6 z + pPv8 z * dHsum6 z w
theorem jetDenotes_Pm8 (z w : Fin 45 → K) : EP_jetDenotes ePm8 z w (dPm8 z w) :=
  EP_mul_jetDenotes (denotes_Pv8 z) (denotes_Hsum6 z) (jetDenotes_Pv8 z w) (jetDenotes_Hsum6 z w)

noncomputable def dPv9 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 9)
theorem jetDenotes_Pv9 (z w : Fin 45 → K) : EP_jetDenotes ePv9 z w (dPv9 z w) := by
  simpa [ePv9, dPv9, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 9) z w)

noncomputable def dPm9 (z w : Fin 45 → K) : K[X] := dPv9 z w * pLsum2 z + pPv9 z * dLsum2 z w
theorem jetDenotes_Pm9 (z w : Fin 45 → K) : EP_jetDenotes ePm9 z w (dPm9 z w) :=
  EP_mul_jetDenotes (denotes_Pv9 z) (denotes_Lsum2 z) (jetDenotes_Pv9 z w) (jetDenotes_Lsum2 z w)

noncomputable def dPv10 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 10)
theorem jetDenotes_Pv10 (z w : Fin 45 → K) : EP_jetDenotes ePv10 z w (dPv10 z w) := by
  simpa [ePv10, dPv10, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 10) z w)

noncomputable def dPm10 (z w : Fin 45 → K) : K[X] := dPv10 z w * pX2 z + pPv10 z * dX2 z w
theorem jetDenotes_Pm10 (z w : Fin 45 → K) : EP_jetDenotes ePm10 z w (dPm10 z w) :=
  EP_mul_jetDenotes (denotes_Pv10 z) (denotes_X2 z) (jetDenotes_Pv10 z w) (jetDenotes_X2 z w)

noncomputable def dPv11 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 11)
theorem jetDenotes_Pv11 (z w : Fin 45 → K) : EP_jetDenotes ePv11 z w (dPv11 z w) := by
  simpa [ePv11, dPv11, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 11) z w)

noncomputable def dPm11 (z w : Fin 45 → K) : K[X] := dPv11 z w * pX1 z + pPv11 z * dX1 z w
theorem jetDenotes_Pm11 (z w : Fin 45 → K) : EP_jetDenotes ePm11 z w (dPm11 z w) :=
  EP_mul_jetDenotes (denotes_Pv11 z) (denotes_X1 z) (jetDenotes_Pv11 z w) (jetDenotes_X1 z w)

noncomputable def dPsum1 (z w : Fin 45 → K) : K[X] := dPm8 z w + dPm9 z w
theorem jetDenotes_Psum1 (z w : Fin 45 → K) : EP_jetDenotes ePsum1 z w (dPsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_Pm8 z w) (jetDenotes_Pm9 z w)

noncomputable def dPsum2 (z w : Fin 45 → K) : K[X] := dPsum1 z w + dPm10 z w
theorem jetDenotes_Psum2 (z w : Fin 45 → K) : EP_jetDenotes ePsum2 z w (dPsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Psum1 z w) (jetDenotes_Pm10 z w)

noncomputable def dPsum3 (z w : Fin 45 → K) : K[X] := dPsum2 z w + dPm11 z w
theorem jetDenotes_Psum3 (z w : Fin 45 → K) : EP_jetDenotes ePsum3 z w (dPsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_Psum2 z w) (jetDenotes_Pm11 z w)

noncomputable def dWv12 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 12)
theorem jetDenotes_Wv12 (z w : Fin 45 → K) : EP_jetDenotes eWv12 z w (dWv12 z w) := by
  simpa [eWv12, dWv12, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 12) z w)

noncomputable def dWm12 (z w : Fin 45 → K) : K[X] := dWv12 z w * pLsum2 z + pWv12 z * dLsum2 z w
theorem jetDenotes_Wm12 (z w : Fin 45 → K) : EP_jetDenotes eWm12 z w (dWm12 z w) :=
  EP_mul_jetDenotes (denotes_Wv12 z) (denotes_Lsum2 z) (jetDenotes_Wv12 z w) (jetDenotes_Lsum2 z w)

noncomputable def dWv13 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 13)
theorem jetDenotes_Wv13 (z w : Fin 45 → K) : EP_jetDenotes eWv13 z w (dWv13 z w) := by
  simpa [eWv13, dWv13, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 13) z w)

noncomputable def dWm13 (z w : Fin 45 → K) : K[X] := dWv13 z w * pX2 z + pWv13 z * dX2 z w
theorem jetDenotes_Wm13 (z w : Fin 45 → K) : EP_jetDenotes eWm13 z w (dWm13 z w) :=
  EP_mul_jetDenotes (denotes_Wv13 z) (denotes_X2 z) (jetDenotes_Wv13 z w) (jetDenotes_X2 z w)

noncomputable def dWv14 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 14)
theorem jetDenotes_Wv14 (z w : Fin 45 → K) : EP_jetDenotes eWv14 z w (dWv14 z w) := by
  simpa [eWv14, dWv14, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 14) z w)

noncomputable def dWm14 (z w : Fin 45 → K) : K[X] := dWv14 z w * pX1 z + pWv14 z * dX1 z w
theorem jetDenotes_Wm14 (z w : Fin 45 → K) : EP_jetDenotes eWm14 z w (dWm14 z w) :=
  EP_mul_jetDenotes (denotes_Wv14 z) (denotes_X1 z) (jetDenotes_Wv14 z w) (jetDenotes_X1 z w)

noncomputable def dWsum1 (z w : Fin 45 → K) : K[X] := dWm12 z w + dWm13 z w
theorem jetDenotes_Wsum1 (z w : Fin 45 → K) : EP_jetDenotes eWsum1 z w (dWsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_Wm12 z w) (jetDenotes_Wm13 z w)

noncomputable def dWsum2 (z w : Fin 45 → K) : K[X] := dWsum1 z w + dWm14 z w
theorem jetDenotes_Wsum2 (z w : Fin 45 → K) : EP_jetDenotes eWsum2 z w (dWsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Wsum1 z w) (jetDenotes_Wm14 z w)

noncomputable def dWplus (z w : Fin 45 → K) : K[X] := dHsum6 z w + dWsum2 z w
theorem jetDenotes_Wplus (z w : Fin 45 → K) : EP_jetDenotes eWplus z w (dWplus z w) :=
  EP_add_jetDenotes (jetDenotes_Hsum6 z w) (jetDenotes_Wsum2 z w)

noncomputable def dMv15 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 15)
theorem jetDenotes_Mv15 (z w : Fin 45 → K) : EP_jetDenotes eMv15 z w (dMv15 z w) := by
  simpa [eMv15, dMv15, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 15) z w)

noncomputable def dMm15 (z w : Fin 45 → K) : K[X] := dMv15 z w * pB0 z + pMv15 z * dB0 z w
theorem jetDenotes_Mm15 (z w : Fin 45 → K) : EP_jetDenotes eMm15 z w (dMm15 z w) :=
  EP_mul_jetDenotes (denotes_Mv15 z) (denotes_B0 z) (jetDenotes_Mv15 z w) (jetDenotes_B0 z w)

noncomputable def dMv16 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 16)
theorem jetDenotes_Mv16 (z w : Fin 45 → K) : EP_jetDenotes eMv16 z w (dMv16 z w) := by
  simpa [eMv16, dMv16, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 16) z w)

noncomputable def dMm16 (z w : Fin 45 → K) : K[X] := dMv16 z w * pB1 z + pMv16 z * dB1 z w
theorem jetDenotes_Mm16 (z w : Fin 45 → K) : EP_jetDenotes eMm16 z w (dMm16 z w) :=
  EP_mul_jetDenotes (denotes_Mv16 z) (denotes_B1 z) (jetDenotes_Mv16 z w) (jetDenotes_B1 z w)

noncomputable def dMv17 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 17)
theorem jetDenotes_Mv17 (z w : Fin 45 → K) : EP_jetDenotes eMv17 z w (dMv17 z w) := by
  simpa [eMv17, dMv17, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 17) z w)

noncomputable def dMm17 (z w : Fin 45 → K) : K[X] := dMv17 z w * pB2 z + pMv17 z * dB2 z w
theorem jetDenotes_Mm17 (z w : Fin 45 → K) : EP_jetDenotes eMm17 z w (dMm17 z w) :=
  EP_mul_jetDenotes (denotes_Mv17 z) (denotes_B2 z) (jetDenotes_Mv17 z w) (jetDenotes_B2 z w)

noncomputable def dMv18 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 18)
theorem jetDenotes_Mv18 (z w : Fin 45 → K) : EP_jetDenotes eMv18 z w (dMv18 z w) := by
  simpa [eMv18, dMv18, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 18) z w)

noncomputable def dMm18 (z w : Fin 45 → K) : K[X] := dMv18 z w * pB3 z + pMv18 z * dB3 z w
theorem jetDenotes_Mm18 (z w : Fin 45 → K) : EP_jetDenotes eMm18 z w (dMm18 z w) :=
  EP_mul_jetDenotes (denotes_Mv18 z) (denotes_B3 z) (jetDenotes_Mv18 z w) (jetDenotes_B3 z w)

noncomputable def dMv19 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 19)
theorem jetDenotes_Mv19 (z w : Fin 45 → K) : EP_jetDenotes eMv19 z w (dMv19 z w) := by
  simpa [eMv19, dMv19, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 19) z w)

noncomputable def dMm19 (z w : Fin 45 → K) : K[X] := dMv19 z w * pB4 z + pMv19 z * dB4 z w
theorem jetDenotes_Mm19 (z w : Fin 45 → K) : EP_jetDenotes eMm19 z w (dMm19 z w) :=
  EP_mul_jetDenotes (denotes_Mv19 z) (denotes_B4 z) (jetDenotes_Mv19 z w) (jetDenotes_B4 z w)

noncomputable def dMv20 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 20)
theorem jetDenotes_Mv20 (z w : Fin 45 → K) : EP_jetDenotes eMv20 z w (dMv20 z w) := by
  simpa [eMv20, dMv20, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 20) z w)

noncomputable def dMm20 (z w : Fin 45 → K) : K[X] := dMv20 z w * pB5 z + pMv20 z * dB5 z w
theorem jetDenotes_Mm20 (z w : Fin 45 → K) : EP_jetDenotes eMm20 z w (dMm20 z w) :=
  EP_mul_jetDenotes (denotes_Mv20 z) (denotes_B5 z) (jetDenotes_Mv20 z w) (jetDenotes_B5 z w)

noncomputable def dMsum1 (z w : Fin 45 → K) : K[X] := dMm15 z w + dMm16 z w
theorem jetDenotes_Msum1 (z w : Fin 45 → K) : EP_jetDenotes eMsum1 z w (dMsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_Mm15 z w) (jetDenotes_Mm16 z w)

noncomputable def dMsum2 (z w : Fin 45 → K) : K[X] := dMsum1 z w + dMm17 z w
theorem jetDenotes_Msum2 (z w : Fin 45 → K) : EP_jetDenotes eMsum2 z w (dMsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Msum1 z w) (jetDenotes_Mm17 z w)

noncomputable def dMsum3 (z w : Fin 45 → K) : K[X] := dMsum2 z w + dMm18 z w
theorem jetDenotes_Msum3 (z w : Fin 45 → K) : EP_jetDenotes eMsum3 z w (dMsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_Msum2 z w) (jetDenotes_Mm18 z w)

noncomputable def dMsum4 (z w : Fin 45 → K) : K[X] := dMsum3 z w + dMm19 z w
theorem jetDenotes_Msum4 (z w : Fin 45 → K) : EP_jetDenotes eMsum4 z w (dMsum4 z w) :=
  EP_add_jetDenotes (jetDenotes_Msum3 z w) (jetDenotes_Mm19 z w)

noncomputable def dMsum5 (z w : Fin 45 → K) : K[X] := dMsum4 z w + dMm20 z w
theorem jetDenotes_Msum5 (z w : Fin 45 → K) : EP_jetDenotes eMsum5 z w (dMsum5 z w) :=
  EP_add_jetDenotes (jetDenotes_Msum4 z w) (jetDenotes_Mm20 z w)

noncomputable def dNv21 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 21)
theorem jetDenotes_Nv21 (z w : Fin 45 → K) : EP_jetDenotes eNv21 z w (dNv21 z w) := by
  simpa [eNv21, dNv21, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 21) z w)

noncomputable def dNm21 (z w : Fin 45 → K) : K[X] := dNv21 z w * pB0 z + pNv21 z * dB0 z w
theorem jetDenotes_Nm21 (z w : Fin 45 → K) : EP_jetDenotes eNm21 z w (dNm21 z w) :=
  EP_mul_jetDenotes (denotes_Nv21 z) (denotes_B0 z) (jetDenotes_Nv21 z w) (jetDenotes_B0 z w)

noncomputable def dNv22 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 22)
theorem jetDenotes_Nv22 (z w : Fin 45 → K) : EP_jetDenotes eNv22 z w (dNv22 z w) := by
  simpa [eNv22, dNv22, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 22) z w)

noncomputable def dNm22 (z w : Fin 45 → K) : K[X] := dNv22 z w * pB1 z + pNv22 z * dB1 z w
theorem jetDenotes_Nm22 (z w : Fin 45 → K) : EP_jetDenotes eNm22 z w (dNm22 z w) :=
  EP_mul_jetDenotes (denotes_Nv22 z) (denotes_B1 z) (jetDenotes_Nv22 z w) (jetDenotes_B1 z w)

noncomputable def dNv23 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 23)
theorem jetDenotes_Nv23 (z w : Fin 45 → K) : EP_jetDenotes eNv23 z w (dNv23 z w) := by
  simpa [eNv23, dNv23, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 23) z w)

noncomputable def dNm23 (z w : Fin 45 → K) : K[X] := dNv23 z w * pB2 z + pNv23 z * dB2 z w
theorem jetDenotes_Nm23 (z w : Fin 45 → K) : EP_jetDenotes eNm23 z w (dNm23 z w) :=
  EP_mul_jetDenotes (denotes_Nv23 z) (denotes_B2 z) (jetDenotes_Nv23 z w) (jetDenotes_B2 z w)

noncomputable def dNv24 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 24)
theorem jetDenotes_Nv24 (z w : Fin 45 → K) : EP_jetDenotes eNv24 z w (dNv24 z w) := by
  simpa [eNv24, dNv24, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 24) z w)

noncomputable def dNm24 (z w : Fin 45 → K) : K[X] := dNv24 z w * pB3 z + pNv24 z * dB3 z w
theorem jetDenotes_Nm24 (z w : Fin 45 → K) : EP_jetDenotes eNm24 z w (dNm24 z w) :=
  EP_mul_jetDenotes (denotes_Nv24 z) (denotes_B3 z) (jetDenotes_Nv24 z w) (jetDenotes_B3 z w)

noncomputable def dNv25 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 25)
theorem jetDenotes_Nv25 (z w : Fin 45 → K) : EP_jetDenotes eNv25 z w (dNv25 z w) := by
  simpa [eNv25, dNv25, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 25) z w)

noncomputable def dNm25 (z w : Fin 45 → K) : K[X] := dNv25 z w * pB4 z + pNv25 z * dB4 z w
theorem jetDenotes_Nm25 (z w : Fin 45 → K) : EP_jetDenotes eNm25 z w (dNm25 z w) :=
  EP_mul_jetDenotes (denotes_Nv25 z) (denotes_B4 z) (jetDenotes_Nv25 z w) (jetDenotes_B4 z w)

noncomputable def dNv26 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 26)
theorem jetDenotes_Nv26 (z w : Fin 45 → K) : EP_jetDenotes eNv26 z w (dNv26 z w) := by
  simpa [eNv26, dNv26, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 26) z w)

noncomputable def dNm26 (z w : Fin 45 → K) : K[X] := dNv26 z w * pB5 z + pNv26 z * dB5 z w
theorem jetDenotes_Nm26 (z w : Fin 45 → K) : EP_jetDenotes eNm26 z w (dNm26 z w) :=
  EP_mul_jetDenotes (denotes_Nv26 z) (denotes_B5 z) (jetDenotes_Nv26 z w) (jetDenotes_B5 z w)

noncomputable def dNsum1 (z w : Fin 45 → K) : K[X] := dNm21 z w + dNm22 z w
theorem jetDenotes_Nsum1 (z w : Fin 45 → K) : EP_jetDenotes eNsum1 z w (dNsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_Nm21 z w) (jetDenotes_Nm22 z w)

noncomputable def dNsum2 (z w : Fin 45 → K) : K[X] := dNsum1 z w + dNm23 z w
theorem jetDenotes_Nsum2 (z w : Fin 45 → K) : EP_jetDenotes eNsum2 z w (dNsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Nsum1 z w) (jetDenotes_Nm23 z w)

noncomputable def dNsum3 (z w : Fin 45 → K) : K[X] := dNsum2 z w + dNm24 z w
theorem jetDenotes_Nsum3 (z w : Fin 45 → K) : EP_jetDenotes eNsum3 z w (dNsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_Nsum2 z w) (jetDenotes_Nm24 z w)

noncomputable def dNsum4 (z w : Fin 45 → K) : K[X] := dNsum3 z w + dNm25 z w
theorem jetDenotes_Nsum4 (z w : Fin 45 → K) : EP_jetDenotes eNsum4 z w (dNsum4 z w) :=
  EP_add_jetDenotes (jetDenotes_Nsum3 z w) (jetDenotes_Nm25 z w)

noncomputable def dNsum5 (z w : Fin 45 → K) : K[X] := dNsum4 z w + dNm26 z w
theorem jetDenotes_Nsum5 (z w : Fin 45 → K) : EP_jetDenotes eNsum5 z w (dNsum5 z w) :=
  EP_add_jetDenotes (jetDenotes_Nsum4 z w) (jetDenotes_Nm26 z w)

noncomputable def dFVv27 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 27)
theorem jetDenotes_FVv27 (z w : Fin 45 → K) : EP_jetDenotes eFVv27 z w (dFVv27 z w) := by
  simpa [eFVv27, dFVv27, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 27) z w)

noncomputable def dFVm27 (z w : Fin 45 → K) : K[X] := dFVv27 z w * pT z + pFVv27 z * dT z w
theorem jetDenotes_FVm27 (z w : Fin 45 → K) : EP_jetDenotes eFVm27 z w (dFVm27 z w) :=
  EP_mul_jetDenotes (denotes_FVv27 z) (denotes_T z) (jetDenotes_FVv27 z w) (jetDenotes_T z w)

noncomputable def dFVv28 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 28)
theorem jetDenotes_FVv28 (z w : Fin 45 → K) : EP_jetDenotes eFVv28 z w (dFVv28 z w) := by
  simpa [eFVv28, dFVv28, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 28) z w)

noncomputable def dFVm28 (z w : Fin 45 → K) : K[X] := dFVv28 z w * pHsum6 z + pFVv28 z * dHsum6 z w
theorem jetDenotes_FVm28 (z w : Fin 45 → K) : EP_jetDenotes eFVm28 z w (dFVm28 z w) :=
  EP_mul_jetDenotes (denotes_FVv28 z) (denotes_Hsum6 z) (jetDenotes_FVv28 z w) (jetDenotes_Hsum6 z w)

noncomputable def dFVv29 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 29)
theorem jetDenotes_FVv29 (z w : Fin 45 → K) : EP_jetDenotes eFVv29 z w (dFVv29 z w) := by
  simpa [eFVv29, dFVv29, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 29) z w)

noncomputable def dFVm29 (z w : Fin 45 → K) : K[X] := dFVv29 z w * pLsum2 z + pFVv29 z * dLsum2 z w
theorem jetDenotes_FVm29 (z w : Fin 45 → K) : EP_jetDenotes eFVm29 z w (dFVm29 z w) :=
  EP_mul_jetDenotes (denotes_FVv29 z) (denotes_Lsum2 z) (jetDenotes_FVv29 z w) (jetDenotes_Lsum2 z w)

noncomputable def dFVv30 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 30)
theorem jetDenotes_FVv30 (z w : Fin 45 → K) : EP_jetDenotes eFVv30 z w (dFVv30 z w) := by
  simpa [eFVv30, dFVv30, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 30) z w)

noncomputable def dFVm30 (z w : Fin 45 → K) : K[X] := dFVv30 z w * pX2 z + pFVv30 z * dX2 z w
theorem jetDenotes_FVm30 (z w : Fin 45 → K) : EP_jetDenotes eFVm30 z w (dFVm30 z w) :=
  EP_mul_jetDenotes (denotes_FVv30 z) (denotes_X2 z) (jetDenotes_FVv30 z w) (jetDenotes_X2 z w)

noncomputable def dFVv31 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 31)
theorem jetDenotes_FVv31 (z w : Fin 45 → K) : EP_jetDenotes eFVv31 z w (dFVv31 z w) := by
  simpa [eFVv31, dFVv31, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 31) z w)

noncomputable def dFVm31 (z w : Fin 45 → K) : K[X] := dFVv31 z w * pX1 z + pFVv31 z * dX1 z w
theorem jetDenotes_FVm31 (z w : Fin 45 → K) : EP_jetDenotes eFVm31 z w (dFVm31 z w) :=
  EP_mul_jetDenotes (denotes_FVv31 z) (denotes_X1 z) (jetDenotes_FVv31 z w) (jetDenotes_X1 z w)

noncomputable def dFVv32 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 32)
theorem jetDenotes_FVv32 (z w : Fin 45 → K) : EP_jetDenotes eFVv32 z w (dFVv32 z w) := by
  simpa [eFVv32, dFVv32, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 32) z w)

noncomputable def dFVm32 (z w : Fin 45 → K) : K[X] := dFVv32 z w * pX0 z + pFVv32 z * dX0 z w
theorem jetDenotes_FVm32 (z w : Fin 45 → K) : EP_jetDenotes eFVm32 z w (dFVm32 z w) :=
  EP_mul_jetDenotes (denotes_FVv32 z) (denotes_X0 z) (jetDenotes_FVv32 z w) (jetDenotes_X0 z w)

noncomputable def dFVsum1 (z w : Fin 45 → K) : K[X] := dFVm27 z w + dFVm28 z w
theorem jetDenotes_FVsum1 (z w : Fin 45 → K) : EP_jetDenotes eFVsum1 z w (dFVsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_FVm27 z w) (jetDenotes_FVm28 z w)

noncomputable def dFVsum2 (z w : Fin 45 → K) : K[X] := dFVsum1 z w + dFVm29 z w
theorem jetDenotes_FVsum2 (z w : Fin 45 → K) : EP_jetDenotes eFVsum2 z w (dFVsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_FVsum1 z w) (jetDenotes_FVm29 z w)

noncomputable def dFVsum3 (z w : Fin 45 → K) : K[X] := dFVsum2 z w + dFVm30 z w
theorem jetDenotes_FVsum3 (z w : Fin 45 → K) : EP_jetDenotes eFVsum3 z w (dFVsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_FVsum2 z w) (jetDenotes_FVm30 z w)

noncomputable def dFVsum4 (z w : Fin 45 → K) : K[X] := dFVsum3 z w + dFVm31 z w
theorem jetDenotes_FVsum4 (z w : Fin 45 → K) : EP_jetDenotes eFVsum4 z w (dFVsum4 z w) :=
  EP_add_jetDenotes (jetDenotes_FVsum3 z w) (jetDenotes_FVm31 z w)

noncomputable def dFVsum5 (z w : Fin 45 → K) : K[X] := dFVsum4 z w + dFVm32 z w
theorem jetDenotes_FVsum5 (z w : Fin 45 → K) : EP_jetDenotes eFVsum5 z w (dFVsum5 z w) :=
  EP_add_jetDenotes (jetDenotes_FVsum4 z w) (jetDenotes_FVm32 z w)

noncomputable def dGVv33 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 33)
theorem jetDenotes_GVv33 (z w : Fin 45 → K) : EP_jetDenotes eGVv33 z w (dGVv33 z w) := by
  simpa [eGVv33, dGVv33, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 33) z w)

noncomputable def dGVm33 (z w : Fin 45 → K) : K[X] := dGVv33 z w * pT z + pGVv33 z * dT z w
theorem jetDenotes_GVm33 (z w : Fin 45 → K) : EP_jetDenotes eGVm33 z w (dGVm33 z w) :=
  EP_mul_jetDenotes (denotes_GVv33 z) (denotes_T z) (jetDenotes_GVv33 z w) (jetDenotes_T z w)

noncomputable def dGVv34 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 34)
theorem jetDenotes_GVv34 (z w : Fin 45 → K) : EP_jetDenotes eGVv34 z w (dGVv34 z w) := by
  simpa [eGVv34, dGVv34, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 34) z w)

noncomputable def dGVm34 (z w : Fin 45 → K) : K[X] := dGVv34 z w * pHsum6 z + pGVv34 z * dHsum6 z w
theorem jetDenotes_GVm34 (z w : Fin 45 → K) : EP_jetDenotes eGVm34 z w (dGVm34 z w) :=
  EP_mul_jetDenotes (denotes_GVv34 z) (denotes_Hsum6 z) (jetDenotes_GVv34 z w) (jetDenotes_Hsum6 z w)

noncomputable def dGVv35 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 35)
theorem jetDenotes_GVv35 (z w : Fin 45 → K) : EP_jetDenotes eGVv35 z w (dGVv35 z w) := by
  simpa [eGVv35, dGVv35, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 35) z w)

noncomputable def dGVm35 (z w : Fin 45 → K) : K[X] := dGVv35 z w * pLsum2 z + pGVv35 z * dLsum2 z w
theorem jetDenotes_GVm35 (z w : Fin 45 → K) : EP_jetDenotes eGVm35 z w (dGVm35 z w) :=
  EP_mul_jetDenotes (denotes_GVv35 z) (denotes_Lsum2 z) (jetDenotes_GVv35 z w) (jetDenotes_Lsum2 z w)

noncomputable def dGVv36 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 36)
theorem jetDenotes_GVv36 (z w : Fin 45 → K) : EP_jetDenotes eGVv36 z w (dGVv36 z w) := by
  simpa [eGVv36, dGVv36, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 36) z w)

noncomputable def dGVm36 (z w : Fin 45 → K) : K[X] := dGVv36 z w * pX2 z + pGVv36 z * dX2 z w
theorem jetDenotes_GVm36 (z w : Fin 45 → K) : EP_jetDenotes eGVm36 z w (dGVm36 z w) :=
  EP_mul_jetDenotes (denotes_GVv36 z) (denotes_X2 z) (jetDenotes_GVv36 z w) (jetDenotes_X2 z w)

noncomputable def dGVv37 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 37)
theorem jetDenotes_GVv37 (z w : Fin 45 → K) : EP_jetDenotes eGVv37 z w (dGVv37 z w) := by
  simpa [eGVv37, dGVv37, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 37) z w)

noncomputable def dGVm37 (z w : Fin 45 → K) : K[X] := dGVv37 z w * pX1 z + pGVv37 z * dX1 z w
theorem jetDenotes_GVm37 (z w : Fin 45 → K) : EP_jetDenotes eGVm37 z w (dGVm37 z w) :=
  EP_mul_jetDenotes (denotes_GVv37 z) (denotes_X1 z) (jetDenotes_GVv37 z w) (jetDenotes_X1 z w)

noncomputable def dGVv38 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 38)
theorem jetDenotes_GVv38 (z w : Fin 45 → K) : EP_jetDenotes eGVv38 z w (dGVv38 z w) := by
  simpa [eGVv38, dGVv38, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 38) z w)

noncomputable def dGVm38 (z w : Fin 45 → K) : K[X] := dGVv38 z w * pX0 z + pGVv38 z * dX0 z w
theorem jetDenotes_GVm38 (z w : Fin 45 → K) : EP_jetDenotes eGVm38 z w (dGVm38 z w) :=
  EP_mul_jetDenotes (denotes_GVv38 z) (denotes_X0 z) (jetDenotes_GVv38 z w) (jetDenotes_X0 z w)

noncomputable def dGVsum1 (z w : Fin 45 → K) : K[X] := dGVm33 z w + dGVm34 z w
theorem jetDenotes_GVsum1 (z w : Fin 45 → K) : EP_jetDenotes eGVsum1 z w (dGVsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_GVm33 z w) (jetDenotes_GVm34 z w)

noncomputable def dGVsum2 (z w : Fin 45 → K) : K[X] := dGVsum1 z w + dGVm35 z w
theorem jetDenotes_GVsum2 (z w : Fin 45 → K) : EP_jetDenotes eGVsum2 z w (dGVsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_GVsum1 z w) (jetDenotes_GVm35 z w)

noncomputable def dGVsum3 (z w : Fin 45 → K) : K[X] := dGVsum2 z w + dGVm36 z w
theorem jetDenotes_GVsum3 (z w : Fin 45 → K) : EP_jetDenotes eGVsum3 z w (dGVsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_GVsum2 z w) (jetDenotes_GVm36 z w)

noncomputable def dGVsum4 (z w : Fin 45 → K) : K[X] := dGVsum3 z w + dGVm37 z w
theorem jetDenotes_GVsum4 (z w : Fin 45 → K) : EP_jetDenotes eGVsum4 z w (dGVsum4 z w) :=
  EP_add_jetDenotes (jetDenotes_GVsum3 z w) (jetDenotes_GVm37 z w)

noncomputable def dGVsum5 (z w : Fin 45 → K) : K[X] := dGVsum4 z w + dGVm38 z w
theorem jetDenotes_GVsum5 (z w : Fin 45 → K) : EP_jetDenotes eGVsum5 z w (dGVsum5 z w) :=
  EP_add_jetDenotes (jetDenotes_GVsum4 z w) (jetDenotes_GVm38 z w)

noncomputable def dYVv39 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 39)
theorem jetDenotes_YVv39 (z w : Fin 45 → K) : EP_jetDenotes eYVv39 z w (dYVv39 z w) := by
  simpa [eYVv39, dYVv39, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 39) z w)

noncomputable def dYVm39 (z w : Fin 45 → K) : K[X] := dYVv39 z w * pT z + pYVv39 z * dT z w
theorem jetDenotes_YVm39 (z w : Fin 45 → K) : EP_jetDenotes eYVm39 z w (dYVm39 z w) :=
  EP_mul_jetDenotes (denotes_YVv39 z) (denotes_T z) (jetDenotes_YVv39 z w) (jetDenotes_T z w)

noncomputable def dYVv40 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 40)
theorem jetDenotes_YVv40 (z w : Fin 45 → K) : EP_jetDenotes eYVv40 z w (dYVv40 z w) := by
  simpa [eYVv40, dYVv40, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 40) z w)

noncomputable def dYVm40 (z w : Fin 45 → K) : K[X] := dYVv40 z w * pHsum6 z + pYVv40 z * dHsum6 z w
theorem jetDenotes_YVm40 (z w : Fin 45 → K) : EP_jetDenotes eYVm40 z w (dYVm40 z w) :=
  EP_mul_jetDenotes (denotes_YVv40 z) (denotes_Hsum6 z) (jetDenotes_YVv40 z w) (jetDenotes_Hsum6 z w)

noncomputable def dYVv41 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 41)
theorem jetDenotes_YVv41 (z w : Fin 45 → K) : EP_jetDenotes eYVv41 z w (dYVv41 z w) := by
  simpa [eYVv41, dYVv41, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 41) z w)

noncomputable def dYVm41 (z w : Fin 45 → K) : K[X] := dYVv41 z w * pLsum2 z + pYVv41 z * dLsum2 z w
theorem jetDenotes_YVm41 (z w : Fin 45 → K) : EP_jetDenotes eYVm41 z w (dYVm41 z w) :=
  EP_mul_jetDenotes (denotes_YVv41 z) (denotes_Lsum2 z) (jetDenotes_YVv41 z w) (jetDenotes_Lsum2 z w)

noncomputable def dYVv42 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 42)
theorem jetDenotes_YVv42 (z w : Fin 45 → K) : EP_jetDenotes eYVv42 z w (dYVv42 z w) := by
  simpa [eYVv42, dYVv42, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 42) z w)

noncomputable def dYVm42 (z w : Fin 45 → K) : K[X] := dYVv42 z w * pX2 z + pYVv42 z * dX2 z w
theorem jetDenotes_YVm42 (z w : Fin 45 → K) : EP_jetDenotes eYVm42 z w (dYVm42 z w) :=
  EP_mul_jetDenotes (denotes_YVv42 z) (denotes_X2 z) (jetDenotes_YVv42 z w) (jetDenotes_X2 z w)

noncomputable def dYVv43 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 43)
theorem jetDenotes_YVv43 (z w : Fin 45 → K) : EP_jetDenotes eYVv43 z w (dYVv43 z w) := by
  simpa [eYVv43, dYVv43, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 43) z w)

noncomputable def dYVm43 (z w : Fin 45 → K) : K[X] := dYVv43 z w * pX1 z + pYVv43 z * dX1 z w
theorem jetDenotes_YVm43 (z w : Fin 45 → K) : EP_jetDenotes eYVm43 z w (dYVm43 z w) :=
  EP_mul_jetDenotes (denotes_YVv43 z) (denotes_X1 z) (jetDenotes_YVv43 z w) (jetDenotes_X1 z w)

noncomputable def dYVv44 (_z w : Fin 45 → K) : K[X] := monomial 0 (w 44)
theorem jetDenotes_YVv44 (z w : Fin 45 → K) : EP_jetDenotes eYVv44 z w (dYVv44 z w) := by
  simpa [eYVv44, dYVv44, Expr.jet] using (EP_monomial_jetDenotes 0 (.v 44) z w)

noncomputable def dYVm44 (z w : Fin 45 → K) : K[X] := dYVv44 z w * pX0 z + pYVv44 z * dX0 z w
theorem jetDenotes_YVm44 (z w : Fin 45 → K) : EP_jetDenotes eYVm44 z w (dYVm44 z w) :=
  EP_mul_jetDenotes (denotes_YVv44 z) (denotes_X0 z) (jetDenotes_YVv44 z w) (jetDenotes_X0 z w)

noncomputable def dYVsum1 (z w : Fin 45 → K) : K[X] := dYVm39 z w + dYVm40 z w
theorem jetDenotes_YVsum1 (z w : Fin 45 → K) : EP_jetDenotes eYVsum1 z w (dYVsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_YVm39 z w) (jetDenotes_YVm40 z w)

noncomputable def dYVsum2 (z w : Fin 45 → K) : K[X] := dYVsum1 z w + dYVm41 z w
theorem jetDenotes_YVsum2 (z w : Fin 45 → K) : EP_jetDenotes eYVsum2 z w (dYVsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_YVsum1 z w) (jetDenotes_YVm41 z w)

noncomputable def dYVsum3 (z w : Fin 45 → K) : K[X] := dYVsum2 z w + dYVm42 z w
theorem jetDenotes_YVsum3 (z w : Fin 45 → K) : EP_jetDenotes eYVsum3 z w (dYVsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_YVsum2 z w) (jetDenotes_YVm42 z w)

noncomputable def dYVsum4 (z w : Fin 45 → K) : K[X] := dYVsum3 z w + dYVm43 z w
theorem jetDenotes_YVsum4 (z w : Fin 45 → K) : EP_jetDenotes eYVsum4 z w (dYVsum4 z w) :=
  EP_add_jetDenotes (jetDenotes_YVsum3 z w) (jetDenotes_YVm43 z w)

noncomputable def dYVsum5 (z w : Fin 45 → K) : K[X] := dYVsum4 z w + dYVm44 z w
theorem jetDenotes_YVsum5 (z w : Fin 45 → K) : EP_jetDenotes eYVsum5 z w (dYVsum5 z w) :=
  EP_add_jetDenotes (jetDenotes_YVsum4 z w) (jetDenotes_YVm44 z w)

noncomputable def dTT (z w : Fin 45 → K) : K[X] := dT z w * pT z + pT z * dT z w
theorem jetDenotes_TT (z w : Fin 45 → K) : EP_jetDenotes eTT z w (dTT z w) :=
  EP_mul_jetDenotes (denotes_T z) (denotes_T z) (jetDenotes_T z w) (jetDenotes_T z w)

noncomputable def dTP (z w : Fin 45 → K) : K[X] := dT z w * pPsum3 z + pT z * dPsum3 z w
theorem jetDenotes_TP (z w : Fin 45 → K) : EP_jetDenotes eTP z w (dTP z w) :=
  EP_mul_jetDenotes (denotes_T z) (denotes_Psum3 z) (jetDenotes_T z w) (jetDenotes_Psum3 z w)

noncomputable def dFsum1 (z w : Fin 45 → K) : K[X] := dTT z w + dTP z w
theorem jetDenotes_Fsum1 (z w : Fin 45 → K) : EP_jetDenotes eFsum1 z w (dFsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_TT z w) (jetDenotes_TP z w)

noncomputable def dFsum2 (z w : Fin 45 → K) : K[X] := dFsum1 z w + dMsum5 z w
theorem jetDenotes_Fsum2 (z w : Fin 45 → K) : EP_jetDenotes eFsum2 z w (dFsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Fsum1 z w) (jetDenotes_Msum5 z w)

noncomputable def dFsum3 (z w : Fin 45 → K) : K[X] := dFsum2 z w + dFVsum5 z w
theorem jetDenotes_Fsum3 (z w : Fin 45 → K) : EP_jetDenotes eFsum3 z w (dFsum3 z w) :=
  EP_add_jetDenotes (jetDenotes_Fsum2 z w) (jetDenotes_FVsum5 z w)

noncomputable def dTW (z w : Fin 45 → K) : K[X] := dT z w * pWplus z + pT z * dWplus z w
theorem jetDenotes_TW (z w : Fin 45 → K) : EP_jetDenotes eTW z w (dTW z w) :=
  EP_mul_jetDenotes (denotes_T z) (denotes_Wplus z) (jetDenotes_T z w) (jetDenotes_Wplus z w)

noncomputable def dGsum1 (z w : Fin 45 → K) : K[X] := dTW z w + dNsum5 z w
theorem jetDenotes_Gsum1 (z w : Fin 45 → K) : EP_jetDenotes eGsum1 z w (dGsum1 z w) :=
  EP_add_jetDenotes (jetDenotes_TW z w) (jetDenotes_Nsum5 z w)

noncomputable def dGsum2 (z w : Fin 45 → K) : K[X] := dGsum1 z w + dGVsum5 z w
theorem jetDenotes_Gsum2 (z w : Fin 45 → K) : EP_jetDenotes eGsum2 z w (dGsum2 z w) :=
  EP_add_jetDenotes (jetDenotes_Gsum1 z w) (jetDenotes_GVsum5 z w)

noncomputable def dFG (z w : Fin 45 → K) : K[X] := dFsum3 z w * pGsum2 z + pFsum3 z * dGsum2 z w
theorem jetDenotes_FG (z w : Fin 45 → K) : EP_jetDenotes eFG z w (dFG z w) :=
  EP_mul_jetDenotes (denotes_Fsum3 z) (denotes_Gsum2 z) (jetDenotes_Fsum3 z w) (jetDenotes_Gsum2 z w)

noncomputable def dYout (z w : Fin 45 → K) : K[X] := dFG z w + dYVsum5 z w
theorem jetDenotes_Yout (z w : Fin 45 → K) : EP_jetDenotes eYout z w (dYout z w) :=
  EP_add_jetDenotes (jetDenotes_FG z w) (jetDenotes_YVsum5 z w)


theorem actualWeakOutput_polynomial_directional (z w : Fin 45 → ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (pYout (fun i => z i + t*w i)).coeff k)
      ((dYout z w).coeff k) 0 := by
  rw [← jetDenotes_Yout z w k]
  exact actualWeakOutput_directional z w k
#print axioms jetDenotes_Yout
#print axioms actualWeakOutput_polynomial_directional
end Chapter10.WeakJacobian.Paper
