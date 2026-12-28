module

public import PertColumn0
public import PertColumn1
public import PertColumn2
public import PertColumn3
public import PertColumn4
public import PertColumn5
public import PertColumn6
public import PertColumn7
public import PertColumn8
public import PertColumn9
public import PertColumn10
public import PertColumn11
public import PertColumn12
public import PertColumn13
public import PertColumn14
public import PertColumn15
public import PertColumn16
public import PertColumn17
public import PertColumn18
public import PertColumn19
public import PertColumn20
public import PertColumn21
public import PertColumn22
public import PertColumn23
public import PertColumn24
public import PertColumn25
public import PertColumn26
public import PertColumn27
public import PertColumn28
public import PertColumn29
public import PertColumn30
public import PertColumn31
public import PertColumn32
public import PertColumn33
public import PertColumn34
public import PertColumn35
public import PertColumn36
public import PertColumn37
public import PertColumn38
public import PertColumn39
public import PertColumn40
public import PertColumn41
public import PertColumn42
public import PertColumn43
public import PertColumn44

@[expose] public section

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
