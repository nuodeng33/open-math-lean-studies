module

public import PertColumnBase
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Polynomial
open scoped Polynomial
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem raw_column9 : dYout baseQ (unitQ 9) = monomial 3 (-48 : ℚ) + monomial 4 (32 : ℚ) + monomial 5 (2171500000020313/11250000000000 : ℚ) + monomial 6 (612699999996460363/450000000000000 : ℚ) + monomial 7 (3077169999994850461/450000000000000 : ℚ) + monomial 8 (65835979999851045689/3600000000000000 : ℚ) + monomial 9 (6458251999990494983/120000000000000 : ℚ) + monomial 10 (389634859999930612097/3600000000000000 : ℚ) + monomial 11 (79303359999978337201/400000000000000 : ℚ) + monomial 12 (73035139999984959497/240000000000000 : ℚ) + monomial 13 (344995100000007787061/900000000000000 : ℚ) + monomial 14 (7324950939999546300001/14400000000000000 : ℚ) + monomial 15 (111730610000000314787/200000000000000 : ℚ) + monomial 16 (70622942000000341073/120000000000000 : ℚ) + monomial 17 (69621998499999934813/120000000000000 : ℚ) + monomial 18 (23307637000000142191/45000000000000 : ℚ) + monomial 19 (1158569300000000986841/2400000000000000 : ℚ) + monomial 20 (3380834000000006771/10000000000000 : ℚ) + monomial 21 (108660421000000020313/360000000000000 : ℚ) + monomial 22 (72326536000000020313/360000000000000 : ℚ) + monomial 23 (1895818/15 : ℚ) + monomial 24 (495357/5 : ℚ) + monomial 25 (136586/3 : ℚ) + monomial 26 (1831451/60 : ℚ) + monomial 27 (988009/60 : ℚ) + monomial 28 (90944/15 : ℚ) + monomial 29 (61069/15 : ℚ) + monomial 30 (17494/15 : ℚ) + monomial 31 (1017/2 : ℚ) + monomial 32 (3287/15 : ℚ) + monomial 33 (24 : ℚ) + monomial 34 (24 : ℚ) + monomial 36 (1 : ℚ) := by
  apply Polynomial.funext
  intro x
  simp only [dX0, dX1, dX2, dX4, dX8, dH6, dH5, dH4, dH3, dH2, dH1, dHsum1, dHsum2, dHsum3, dHsum4, dHsum5, dHsum6, dL2, dL1, dLsum1, dLsum2, dT, dB0, dB1, dB2, dB3, dB4, dB5, dPv8, dPm8, dPv9, dPm9, dPv10, dPm10, dPv11, dPm11, dPsum1, dPsum2, dPsum3, dWv12, dWm12, dWv13, dWm13, dWv14, dWm14, dWsum1, dWsum2, dWplus, dMv15, dMm15, dMv16, dMm16, dMv17, dMm17, dMv18, dMm18, dMv19, dMm19, dMv20, dMm20, dMsum1, dMsum2, dMsum3, dMsum4, dMsum5, dNv21, dNm21, dNv22, dNm22, dNv23, dNm23, dNv24, dNm24, dNv25, dNm25, dNv26, dNm26, dNsum1, dNsum2, dNsum3, dNsum4, dNsum5, dFVv27, dFVm27, dFVv28, dFVm28, dFVv29, dFVm29, dFVv30, dFVm30, dFVv31, dFVm31, dFVv32, dFVm32, dFVsum1, dFVsum2, dFVsum3, dFVsum4, dFVsum5, dGVv33, dGVm33, dGVv34, dGVm34, dGVv35, dGVm35, dGVv36, dGVm36, dGVv37, dGVm37, dGVv38, dGVm38, dGVsum1, dGVsum2, dGVsum3, dGVsum4, dGVsum5, dYVv39, dYVm39, dYVv40, dYVm40, dYVv41, dYVm41, dYVv42, dYVm42, dYVv43, dYVm43, dYVv44, dYVm44, dYVsum1, dYVsum2, dYVsum3, dYVsum4, dYVsum5, dTT, dTP, dFsum1, dFsum2, dFsum3, dTW, dGsum1, dGsum2, dFG, dYout, pX0, pX1, pX2, pX4, pX8, pH6, pH5, pH4, pH3, pH2, pH1, pHsum1, pHsum2, pHsum3, pHsum4, pHsum5, pHsum6, pL2, pL1, pLsum1, pLsum2, pT, pB0, pB1, pB2, pB3, pB4, pB5, pPv8, pPm8, pPv9, pPm9, pPv10, pPm10, pPv11, pPm11, pPsum1, pPsum2, pPsum3, pWv12, pWm12, pWv13, pWm13, pWv14, pWm14, pWsum1, pWsum2, pWplus, pMv15, pMm15, pMv16, pMm16, pMv17, pMm17, pMv18, pMm18, pMv19, pMm19, pMv20, pMm20, pMsum1, pMsum2, pMsum3, pMsum4, pMsum5, pNv21, pNm21, pNv22, pNm22, pNv23, pNm23, pNv24, pNm24, pNv25, pNm25, pNv26, pNm26, pNsum1, pNsum2, pNsum3, pNsum4, pNsum5, pFVv27, pFVm27, pFVv28, pFVm28, pFVv29, pFVm29, pFVv30, pFVm30, pFVv31, pFVm31, pFVv32, pFVm32, pFVsum1, pFVsum2, pFVsum3, pFVsum4, pFVsum5, pGVv33, pGVm33, pGVv34, pGVm34, pGVv35, pGVm35, pGVv36, pGVm36, pGVv37, pGVm37, pGVv38, pGVm38, pGVsum1, pGVsum2, pGVsum3, pGVsum4, pGVsum5, pYVv39, pYVm39, pYVv40, pYVm40, pYVv41, pYVm41, pYVv42, pYVm42, pYVv43, pYVm43, pYVv44, pYVm44, pYVsum1, pYVsum2, pYVsum3, pYVsum4, pYVsum5, pTT, pTP, pFsum1, pFsum2, pFsum3, pTW, pGsum1, pGsum2, pFG, pYout, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_monomial, baseQ, unitQ]
  norm_num [List.getD]
  ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem checked_column9 : dYout baseQ (unitQ 9) = expectedColumn 9 := by
  rw [raw_column9]
  ext k
  by_cases h : k < 43
  · have hz : k = k := rfl
    have hk : k < 43 := h
    rw [expectedColumn_coeff _ h]
    interval_cases k <;> simp only [Polynomial.coeff_add, Polynomial.coeff_monomial_apply] <;> decide +kernel
  · rw [expectedColumn_high _ (by omega)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega, show k ≠ 11 by omega, show k ≠ 12 by omega, show k ≠ 13 by omega, show k ≠ 14 by omega, show k ≠ 15 by omega, show k ≠ 16 by omega, show k ≠ 17 by omega, show k ≠ 18 by omega, show k ≠ 19 by omega, show k ≠ 20 by omega, show k ≠ 21 by omega, show k ≠ 22 by omega, show k ≠ 23 by omega, show k ≠ 24 by omega, show k ≠ 25 by omega, show k ≠ 26 by omega, show k ≠ 27 by omega, show k ≠ 28 by omega, show k ≠ 29 by omega, show k ≠ 30 by omega, show k ≠ 31 by omega, show k ≠ 32 by omega, show k ≠ 33 by omega, show k ≠ 34 by omega, show k ≠ 35 by omega, show k ≠ 36 by omega, show k ≠ 37 by omega, show k ≠ 38 by omega, show k ≠ 39 by omega, show k ≠ 40 by omega, show k ≠ 41 by omega, show k ≠ 42 by omega]
#print axioms raw_column9
#print axioms checked_column9
end Chapter10.WeakJacobian.Paper.Pert
