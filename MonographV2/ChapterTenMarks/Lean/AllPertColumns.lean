import PertColumn0
import PertColumn1
import PertColumn2
import PertColumn3
import PertColumn4
import PertColumn5
import PertColumn6
import PertColumn7
import PertColumn8
import PertColumn9
import PertColumn10
import PertColumn11
import PertColumn12
import PertColumn13
import PertColumn14
import PertColumn15
import PertColumn16
import PertColumn17
import PertColumn18
import PertColumn19
import PertColumn20
import PertColumn21
import PertColumn22
import PertColumn23
import PertColumn24
import PertColumn25
import PertColumn26
import PertColumn27
import PertColumn28
import PertColumn29
import PertColumn30
import PertColumn31
import PertColumn32
import PertColumn33
import PertColumn34
import PertColumn35
import PertColumn36
import PertColumn37
import PertColumn38
import PertColumn39
import PertColumn40
import PertColumn41
import PertColumn42
import PertColumn43
import PertColumn44

namespace Chapter10.WeakJacobian.Paper.Pert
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
    (eYout k.val).jet baseQ (unitQ j) = entry Perturbed.Tab.top k.val j.val := by
  rw [jetDenotes_Yout baseQ (unitQ j) k.val, all_output_columns j,
    expectedColumn_coeff j k.isLt]

theorem outputRow_derivative_real (k : Fin 43) (j : Fin 45) :
    HasDerivAt
      (fun t : ℝ => (pYout (fun i => (baseQ i : ℝ) + t * (unitQ j i : ℝ))).coeff k.val)
      (↑(entry Perturbed.Tab.top k.val j.val) : ℝ) 0 := by
  have h := actualWeakOutput_directional (fun i => (baseQ i : ℝ)) (fun i => (unitQ j i : ℝ)) k.val
  rw [Expr.jet_ratCast, all_output_rows] at h
  exact h

#print axioms all_output_columns
#print axioms all_output_rows
#print axioms outputRow_derivative_real
end Chapter10.WeakJacobian.Paper.Pert
