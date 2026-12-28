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

theorem manuscript_row0 :
    rowBound (errI ri ji 0) ≤ 150535536026752455641 ∧
    rowBound (ri 0) ≤ 167016826351374710297591808 ∧
    (dotI (ri 0) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope0 : 2 * rowBound (errI ri ji 0) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row0.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row0 : rowBound (ri 0) ≤ 256 * scale :=
  manuscript_row0.2.1.trans (by decide +kernel)
theorem cert_res0 : (dotI (ri 0) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row0.2.2.trans (by decide +kernel)

theorem manuscript_row1 :
    rowBound (errI ri ji 1) ≤ 150535536026752455641 ∧
    rowBound (ri 1) ≤ 167016826351374710297591808 ∧
    (dotI (ri 1) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope1 : 2 * rowBound (errI ri ji 1) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row1.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row1 : rowBound (ri 1) ≤ 256 * scale :=
  manuscript_row1.2.1.trans (by decide +kernel)
theorem cert_res1 : (dotI (ri 1) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row1.2.2.trans (by decide +kernel)

theorem manuscript_row2 :
    rowBound (errI ri ji 2) ≤ 150535536026752455641 ∧
    rowBound (ri 2) ≤ 167016826351374710297591808 ∧
    (dotI (ri 2) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope2 : 2 * rowBound (errI ri ji 2) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row2.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row2 : rowBound (ri 2) ≤ 256 * scale :=
  manuscript_row2.2.1.trans (by decide +kernel)
theorem cert_res2 : (dotI (ri 2) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row2.2.2.trans (by decide +kernel)

theorem manuscript_row3 :
    rowBound (errI ri ji 3) ≤ 150535536026752455641 ∧
    rowBound (ri 3) ≤ 167016826351374710297591808 ∧
    (dotI (ri 3) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope3 : 2 * rowBound (errI ri ji 3) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row3.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row3 : rowBound (ri 3) ≤ 256 * scale :=
  manuscript_row3.2.1.trans (by decide +kernel)
theorem cert_res3 : (dotI (ri 3) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row3.2.2.trans (by decide +kernel)

theorem manuscript_row4 :
    rowBound (errI ri ji 4) ≤ 150535536026752455641 ∧
    rowBound (ri 4) ≤ 167016826351374710297591808 ∧
    (dotI (ri 4) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope4 : 2 * rowBound (errI ri ji 4) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row4.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row4 : rowBound (ri 4) ≤ 256 * scale :=
  manuscript_row4.2.1.trans (by decide +kernel)
theorem cert_res4 : (dotI (ri 4) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row4.2.2.trans (by decide +kernel)

theorem manuscript_row5 :
    rowBound (errI ri ji 5) ≤ 150535536026752455641 ∧
    rowBound (ri 5) ≤ 167016826351374710297591808 ∧
    (dotI (ri 5) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope5 : 2 * rowBound (errI ri ji 5) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row5.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row5 : rowBound (ri 5) ≤ 256 * scale :=
  manuscript_row5.2.1.trans (by decide +kernel)
theorem cert_res5 : (dotI (ri 5) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row5.2.2.trans (by decide +kernel)

theorem manuscript_row6 :
    rowBound (errI ri ji 6) ≤ 150535536026752455641 ∧
    rowBound (ri 6) ≤ 167016826351374710297591808 ∧
    (dotI (ri 6) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope6 : 2 * rowBound (errI ri ji 6) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row6.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row6 : rowBound (ri 6) ≤ 256 * scale :=
  manuscript_row6.2.1.trans (by decide +kernel)
theorem cert_res6 : (dotI (ri 6) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row6.2.2.trans (by decide +kernel)

theorem manuscript_row7 :
    rowBound (errI ri ji 7) ≤ 150535536026752455641 ∧
    rowBound (ri 7) ≤ 167016826351374710297591808 ∧
    (dotI (ri 7) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope7 : 2 * rowBound (errI ri ji 7) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row7.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row7 : rowBound (ri 7) ≤ 256 * scale :=
  manuscript_row7.2.1.trans (by decide +kernel)
theorem cert_res7 : (dotI (ri 7) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row7.2.2.trans (by decide +kernel)

end MultiplicationBudget.Degree30.Checks
