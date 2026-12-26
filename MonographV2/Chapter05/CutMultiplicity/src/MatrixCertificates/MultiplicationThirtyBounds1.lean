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

theorem manuscript_row8 :
    rowBound (errI ri ji 8) ≤ 150535536026752455641 ∧
    rowBound (ri 8) ≤ 167016826351374710297591808 ∧
    (dotI (ri 8) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope8 : 2 * rowBound (errI ri ji 8) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row8.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row8 : rowBound (ri 8) ≤ 256 * scale :=
  manuscript_row8.2.1.trans (by decide +kernel)
theorem cert_res8 : (dotI (ri 8) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row8.2.2.trans (by decide +kernel)

theorem manuscript_row9 :
    rowBound (errI ri ji 9) ≤ 150535536026752455641 ∧
    rowBound (ri 9) ≤ 167016826351374710297591808 ∧
    (dotI (ri 9) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope9 : 2 * rowBound (errI ri ji 9) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row9.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row9 : rowBound (ri 9) ≤ 256 * scale :=
  manuscript_row9.2.1.trans (by decide +kernel)
theorem cert_res9 : (dotI (ri 9) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row9.2.2.trans (by decide +kernel)

theorem manuscript_row10 :
    rowBound (errI ri ji 10) ≤ 150535536026752455641 ∧
    rowBound (ri 10) ≤ 167016826351374710297591808 ∧
    (dotI (ri 10) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope10 : 2 * rowBound (errI ri ji 10) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row10.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row10 : rowBound (ri 10) ≤ 256 * scale :=
  manuscript_row10.2.1.trans (by decide +kernel)
theorem cert_res10 : (dotI (ri 10) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row10.2.2.trans (by decide +kernel)

theorem manuscript_row11 :
    rowBound (errI ri ji 11) ≤ 150535536026752455641 ∧
    rowBound (ri 11) ≤ 167016826351374710297591808 ∧
    (dotI (ri 11) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope11 : 2 * rowBound (errI ri ji 11) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row11.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row11 : rowBound (ri 11) ≤ 256 * scale :=
  manuscript_row11.2.1.trans (by decide +kernel)
theorem cert_res11 : (dotI (ri 11) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row11.2.2.trans (by decide +kernel)

theorem manuscript_row12 :
    rowBound (errI ri ji 12) ≤ 150535536026752455641 ∧
    rowBound (ri 12) ≤ 167016826351374710297591808 ∧
    (dotI (ri 12) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope12 : 2 * rowBound (errI ri ji 12) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row12.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row12 : rowBound (ri 12) ≤ 256 * scale :=
  manuscript_row12.2.1.trans (by decide +kernel)
theorem cert_res12 : (dotI (ri 12) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row12.2.2.trans (by decide +kernel)

theorem manuscript_row13 :
    rowBound (errI ri ji 13) ≤ 150535536026752455641 ∧
    rowBound (ri 13) ≤ 167016826351374710297591808 ∧
    (dotI (ri 13) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope13 : 2 * rowBound (errI ri ji 13) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row13.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row13 : rowBound (ri 13) ≤ 256 * scale :=
  manuscript_row13.2.1.trans (by decide +kernel)
theorem cert_res13 : (dotI (ri 13) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row13.2.2.trans (by decide +kernel)

theorem manuscript_row14 :
    rowBound (errI ri ji 14) ≤ 150535536026752455641 ∧
    rowBound (ri 14) ≤ 167016826351374710297591808 ∧
    (dotI (ri 14) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope14 : 2 * rowBound (errI ri ji 14) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row14.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row14 : rowBound (ri 14) ≤ 256 * scale :=
  manuscript_row14.2.1.trans (by decide +kernel)
theorem cert_res14 : (dotI (ri 14) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row14.2.2.trans (by decide +kernel)

theorem manuscript_row15 :
    rowBound (errI ri ji 15) ≤ 150535536026752455641 ∧
    rowBound (ri 15) ≤ 167016826351374710297591808 ∧
    (dotI (ri 15) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope15 : 2 * rowBound (errI ri ji 15) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row15.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row15 : rowBound (ri 15) ≤ 256 * scale :=
  manuscript_row15.2.1.trans (by decide +kernel)
theorem cert_res15 : (dotI (ri 15) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row15.2.2.trans (by decide +kernel)

end MultiplicationBudget.Degree30.Checks
