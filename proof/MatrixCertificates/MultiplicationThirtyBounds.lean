module

public import MatrixCertificates.MultiplicationThirtyBounds0
public import MatrixCertificates.MultiplicationThirtyBounds1
public import MatrixCertificates.MultiplicationThirtyBounds2
public import MatrixCertificates.MultiplicationThirtyBounds3

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic

theorem slope (i : Fin 31) : 2 * rowBound (errI ri ji i) ≤ scale := by
  fin_cases i
  · exact cert_slope0
  · exact cert_slope1
  · exact cert_slope2
  · exact cert_slope3
  · exact cert_slope4
  · exact cert_slope5
  · exact cert_slope6
  · exact cert_slope7
  · exact cert_slope8
  · exact cert_slope9
  · exact cert_slope10
  · exact cert_slope11
  · exact cert_slope12
  · exact cert_slope13
  · exact cert_slope14
  · exact cert_slope15
  · exact cert_slope16
  · exact cert_slope17
  · exact cert_slope18
  · exact cert_slope19
  · exact cert_slope20
  · exact cert_slope21
  · exact cert_slope22
  · exact cert_slope23
  · exact cert_slope24
  · exact cert_slope25
  · exact cert_slope26
  · exact cert_slope27
  · exact cert_slope28
  · exact cert_slope29
  · exact cert_slope30

theorem row (i : Fin 31) : rowBound (ri i) ≤ 256 * scale := by
  fin_cases i
  · exact cert_row0
  · exact cert_row1
  · exact cert_row2
  · exact cert_row3
  · exact cert_row4
  · exact cert_row5
  · exact cert_row6
  · exact cert_row7
  · exact cert_row8
  · exact cert_row9
  · exact cert_row10
  · exact cert_row11
  · exact cert_row12
  · exact cert_row13
  · exact cert_row14
  · exact cert_row15
  · exact cert_row16
  · exact cert_row17
  · exact cert_row18
  · exact cert_row19
  · exact cert_row20
  · exact cert_row21
  · exact cert_row22
  · exact cert_row23
  · exact cert_row24
  · exact cert_row25
  · exact cert_row26
  · exact cert_row27
  · exact cert_row28
  · exact cert_row29
  · exact cert_row30

theorem res (i : Fin 31) : (dotI (ri i) (fun k => fc k + -(if k=30 then 1 else 0))).bound ≤ 2^36 := by
  fin_cases i
  · exact cert_res0
  · exact cert_res1
  · exact cert_res2
  · exact cert_res3
  · exact cert_res4
  · exact cert_res5
  · exact cert_res6
  · exact cert_res7
  · exact cert_res8
  · exact cert_res9
  · exact cert_res10
  · exact cert_res11
  · exact cert_res12
  · exact cert_res13
  · exact cert_res14
  · exact cert_res15
  · exact cert_res16
  · exact cert_res17
  · exact cert_res18
  · exact cert_res19
  · exact cert_res20
  · exact cert_res21
  · exact cert_res22
  · exact cert_res23
  · exact cert_res24
  · exact cert_res25
  · exact cert_res26
  · exact cert_res27
  · exact cert_res28
  · exact cert_res29
  · exact cert_res30

end MultiplicationBudget.Degree30.Checks
