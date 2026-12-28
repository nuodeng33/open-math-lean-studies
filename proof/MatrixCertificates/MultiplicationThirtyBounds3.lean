module

-- Rows from degree30/export_bounds.py, strengthened to the manuscript bounds.
public import MatrixCertificates.MultiplicationThirtyData
public import MatrixCertificates.IntervalBounds

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem manuscript_row24 :
    rowBound (errI ri ji 24) ≤ 150535536026752455641 ∧
    rowBound (ri 24) ≤ 167016826351374710297591808 ∧
    (dotI (ri 24) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope24 : 2 * rowBound (errI ri ji 24) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row24.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row24 : rowBound (ri 24) ≤ 256 * scale :=
  manuscript_row24.2.1.trans (by decide +kernel)
theorem cert_res24 : (dotI (ri 24) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row24.2.2.trans (by decide +kernel)

theorem manuscript_row25 :
    rowBound (errI ri ji 25) ≤ 150535536026752455641 ∧
    rowBound (ri 25) ≤ 167016826351374710297591808 ∧
    (dotI (ri 25) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope25 : 2 * rowBound (errI ri ji 25) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row25.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row25 : rowBound (ri 25) ≤ 256 * scale :=
  manuscript_row25.2.1.trans (by decide +kernel)
theorem cert_res25 : (dotI (ri 25) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row25.2.2.trans (by decide +kernel)

theorem manuscript_row26 :
    rowBound (errI ri ji 26) ≤ 150535536026752455641 ∧
    rowBound (ri 26) ≤ 167016826351374710297591808 ∧
    (dotI (ri 26) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope26 : 2 * rowBound (errI ri ji 26) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row26.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row26 : rowBound (ri 26) ≤ 256 * scale :=
  manuscript_row26.2.1.trans (by decide +kernel)
theorem cert_res26 : (dotI (ri 26) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row26.2.2.trans (by decide +kernel)

theorem manuscript_row27 :
    rowBound (errI ri ji 27) ≤ 150535536026752455641 ∧
    rowBound (ri 27) ≤ 167016826351374710297591808 ∧
    (dotI (ri 27) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope27 : 2 * rowBound (errI ri ji 27) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row27.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row27 : rowBound (ri 27) ≤ 256 * scale :=
  manuscript_row27.2.1.trans (by decide +kernel)
theorem cert_res27 : (dotI (ri 27) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row27.2.2.trans (by decide +kernel)

theorem manuscript_row28 :
    rowBound (errI ri ji 28) ≤ 150535536026752455641 ∧
    rowBound (ri 28) ≤ 167016826351374710297591808 ∧
    (dotI (ri 28) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope28 : 2 * rowBound (errI ri ji 28) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row28.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row28 : rowBound (ri 28) ≤ 256 * scale :=
  manuscript_row28.2.1.trans (by decide +kernel)
theorem cert_res28 : (dotI (ri 28) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row28.2.2.trans (by decide +kernel)

theorem manuscript_row29 :
    rowBound (errI ri ji 29) ≤ 150535536026752455641 ∧
    rowBound (ri 29) ≤ 167016826351374710297591808 ∧
    (dotI (ri 29) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope29 : 2 * rowBound (errI ri ji 29) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row29.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row29 : rowBound (ri 29) ≤ 256 * scale :=
  manuscript_row29.2.1.trans (by decide +kernel)
theorem cert_res29 : (dotI (ri 29) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row29.2.2.trans (by decide +kernel)

theorem manuscript_row30 :
    rowBound (errI ri ji 30) ≤ 150535536026752455641 ∧
    rowBound (ri 30) ≤ 167016826351374710297591808 ∧
    (dotI (ri 30) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope30 : 2 * rowBound (errI ri ji 30) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row30.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row30 : rowBound (ri 30) ≤ 256 * scale :=
  manuscript_row30.2.1.trans (by decide +kernel)
theorem cert_res30 : (dotI (ri 30) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row30.2.2.trans (by decide +kernel)

end MultiplicationBudget.Degree30.Checks
