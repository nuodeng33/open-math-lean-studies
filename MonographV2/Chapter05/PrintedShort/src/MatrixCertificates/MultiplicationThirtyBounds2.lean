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

theorem manuscript_row16 :
    rowBound (errI ri ji 16) ≤ 150535536026752455641 ∧
    rowBound (ri 16) ≤ 167016826351374710297591808 ∧
    (dotI (ri 16) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope16 : 2 * rowBound (errI ri ji 16) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row16.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row16 : rowBound (ri 16) ≤ 256 * scale :=
  manuscript_row16.2.1.trans (by decide +kernel)
theorem cert_res16 : (dotI (ri 16) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row16.2.2.trans (by decide +kernel)

theorem manuscript_row17 :
    rowBound (errI ri ji 17) ≤ 150535536026752455641 ∧
    rowBound (ri 17) ≤ 167016826351374710297591808 ∧
    (dotI (ri 17) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope17 : 2 * rowBound (errI ri ji 17) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row17.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row17 : rowBound (ri 17) ≤ 256 * scale :=
  manuscript_row17.2.1.trans (by decide +kernel)
theorem cert_res17 : (dotI (ri 17) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row17.2.2.trans (by decide +kernel)

theorem manuscript_row18 :
    rowBound (errI ri ji 18) ≤ 150535536026752455641 ∧
    rowBound (ri 18) ≤ 167016826351374710297591808 ∧
    (dotI (ri 18) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope18 : 2 * rowBound (errI ri ji 18) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row18.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row18 : rowBound (ri 18) ≤ 256 * scale :=
  manuscript_row18.2.1.trans (by decide +kernel)
theorem cert_res18 : (dotI (ri 18) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row18.2.2.trans (by decide +kernel)

theorem manuscript_row19 :
    rowBound (errI ri ji 19) ≤ 150535536026752455641 ∧
    rowBound (ri 19) ≤ 167016826351374710297591808 ∧
    (dotI (ri 19) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope19 : 2 * rowBound (errI ri ji 19) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row19.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row19 : rowBound (ri 19) ≤ 256 * scale :=
  manuscript_row19.2.1.trans (by decide +kernel)
theorem cert_res19 : (dotI (ri 19) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row19.2.2.trans (by decide +kernel)

theorem manuscript_row20 :
    rowBound (errI ri ji 20) ≤ 150535536026752455641 ∧
    rowBound (ri 20) ≤ 167016826351374710297591808 ∧
    (dotI (ri 20) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope20 : 2 * rowBound (errI ri ji 20) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row20.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row20 : rowBound (ri 20) ≤ 256 * scale :=
  manuscript_row20.2.1.trans (by decide +kernel)
theorem cert_res20 : (dotI (ri 20) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row20.2.2.trans (by decide +kernel)

theorem manuscript_row21 :
    rowBound (errI ri ji 21) ≤ 150535536026752455641 ∧
    rowBound (ri 21) ≤ 167016826351374710297591808 ∧
    (dotI (ri 21) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope21 : 2 * rowBound (errI ri ji 21) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row21.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row21 : rowBound (ri 21) ≤ 256 * scale :=
  manuscript_row21.2.1.trans (by decide +kernel)
theorem cert_res21 : (dotI (ri 21) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row21.2.2.trans (by decide +kernel)

theorem manuscript_row22 :
    rowBound (errI ri ji 22) ≤ 150535536026752455641 ∧
    rowBound (ri 22) ≤ 167016826351374710297591808 ∧
    (dotI (ri 22) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope22 : 2 * rowBound (errI ri ji 22) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row22.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row22 : rowBound (ri 22) ≤ 256 * scale :=
  manuscript_row22.2.1.trans (by decide +kernel)
theorem cert_res22 : (dotI (ri 22) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row22.2.2.trans (by decide +kernel)

theorem manuscript_row23 :
    rowBound (errI ri ji 23) ≤ 150535536026752455641 ∧
    rowBound (ri 23) ≤ 167016826351374710297591808 ∧
    (dotI (ri 23) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 3066595643 := by
  decide +kernel

theorem cert_slope23 : 2 * rowBound (errI ri ji 23) ≤ scale :=
  (mul_le_mul_of_nonneg_left manuscript_row23.1 (by decide : 0 ≤ (2 : ℤ))).trans (by decide +kernel)
theorem cert_row23 : rowBound (ri 23) ≤ 256 * scale :=
  manuscript_row23.2.1.trans (by decide +kernel)
theorem cert_res23 : (dotI (ri 23) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 :=
  manuscript_row23.2.2.trans (by decide +kernel)

end MultiplicationBudget.Degree30.Checks
