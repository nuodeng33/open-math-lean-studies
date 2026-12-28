module

public import WeakColumn0
public import WeakColumn1
public import WeakColumn2
public import WeakColumn3
public import WeakColumn4
public import WeakColumn5
public import WeakColumn6
public import WeakColumn7
public import WeakColumn8
public import WeakColumn9
public import WeakColumn10
public import WeakColumn11
public import WeakColumn12
public import WeakColumn13
public import WeakColumn14
public import WeakColumn15
public import WeakColumn16
public import WeakColumn17
public import WeakColumn18
public import WeakColumn19
public import WeakColumn20
public import WeakColumn21
public import WeakColumn22
public import WeakColumn23
public import WeakColumn24
public import WeakColumn25
public import WeakColumn26
public import WeakColumn27
public import WeakColumn28
public import WeakColumn29
public import WeakColumn30
public import WeakColumn31
public import WeakColumn32
public import WeakColumn33
public import WeakColumn34
public import WeakColumn35
public import WeakColumn36
public import WeakColumn37
public import WeakColumn38
public import WeakColumn39
public import WeakColumn40
public import WeakColumn41
public import WeakColumn42
public import WeakColumn43
public import WeakColumn44

@[expose] public section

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
