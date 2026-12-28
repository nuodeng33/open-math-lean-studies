import WeakColumn0
import WeakColumn1
import WeakColumn2
import WeakColumn3
import WeakColumn4
import WeakColumn5
import WeakColumn6
import WeakColumn7
import WeakColumn8
import WeakColumn9
import WeakColumn10
import WeakColumn11
import WeakColumn12
import WeakColumn13
import WeakColumn14
import WeakColumn15
import WeakColumn16
import WeakColumn17
import WeakColumn18
import WeakColumn19
import WeakColumn20
import WeakColumn21
import WeakColumn22
import WeakColumn23
import WeakColumn24
import WeakColumn25
import WeakColumn26
import WeakColumn27
import WeakColumn28
import WeakColumn29
import WeakColumn30
import WeakColumn31
import WeakColumn32
import WeakColumn33
import WeakColumn34
import WeakColumn35
import WeakColumn36
import WeakColumn37
import WeakColumn38
import WeakColumn39
import WeakColumn40
import WeakColumn41
import WeakColumn42
import WeakColumn43
import WeakColumn44

namespace Chapter10.WeakJacobian.Paper
open Polynomial
open Chapter10.SevenMarkRationalCertificate
theorem all_output_columns (j : Fin 45) :
    dYout baseQ (unitQ j) = expectedColumn j := by
  fin_cases j
  · exact checked_column0
  · exact checked_column1
  · exact checked_column2
  · exact checked_column3
  · exact checked_column4
  · exact checked_column5
  · exact checked_column6
  · exact checked_column7
  · exact checked_column8
  · exact checked_column9
  · exact checked_column10
  · exact checked_column11
  · exact checked_column12
  · exact checked_column13
  · exact checked_column14
  · exact checked_column15
  · exact checked_column16
  · exact checked_column17
  · exact checked_column18
  · exact checked_column19
  · exact checked_column20
  · exact checked_column21
  · exact checked_column22
  · exact checked_column23
  · exact checked_column24
  · exact checked_column25
  · exact checked_column26
  · exact checked_column27
  · exact checked_column28
  · exact checked_column29
  · exact checked_column30
  · exact checked_column31
  · exact checked_column32
  · exact checked_column33
  · exact checked_column34
  · exact checked_column35
  · exact checked_column36
  · exact checked_column37
  · exact checked_column38
  · exact checked_column39
  · exact checked_column40
  · exact checked_column41
  · exact checked_column42
  · exact checked_column43
  · exact checked_column44

theorem all_output_rows (k : Fin 43) (j : Fin 45) :
    (eYout k.val).jet baseQ (unitQ j) = entry top k.val j.val := by
  rw [jetDenotes_Yout baseQ (unitQ j) k.val, all_output_columns j,
    expectedColumn_coeff j k.isLt]

theorem outputRow_derivative_real (k : Fin 43) (j : Fin 45) :
    HasDerivAt
      (fun t : ℝ => (pYout (fun i => (baseQ i : ℝ) + t * (unitQ j i : ℝ))).coeff k.val)
      (↑(entry top k.val j.val) : ℝ) 0 := by
  have h := actualWeakOutput_directional (fun i => (baseQ i : ℝ)) (fun i => (unitQ j i : ℝ)) k.val
  rw [Expr.jet_ratCast, all_output_rows] at h
  exact h

#print axioms all_output_columns
#print axioms all_output_rows
#print axioms outputRow_derivative_real
end Chapter10.WeakJacobian.Paper
