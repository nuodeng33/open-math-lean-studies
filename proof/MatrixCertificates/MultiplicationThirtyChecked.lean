module

public import MatrixCertificates.MultiplicationThirtyRows.R00
public import MatrixCertificates.MultiplicationThirtyRows.R01
public import MatrixCertificates.MultiplicationThirtyRows.R02
public import MatrixCertificates.MultiplicationThirtyRows.R03
public import MatrixCertificates.MultiplicationThirtyRows.R04
public import MatrixCertificates.MultiplicationThirtyRows.R05
public import MatrixCertificates.MultiplicationThirtyRows.R06
public import MatrixCertificates.MultiplicationThirtyRows.R07
public import MatrixCertificates.MultiplicationThirtyRows.R08
public import MatrixCertificates.MultiplicationThirtyRows.R09
public import MatrixCertificates.MultiplicationThirtyRows.R10
public import MatrixCertificates.MultiplicationThirtyRows.R11
public import MatrixCertificates.MultiplicationThirtyRows.R12
public import MatrixCertificates.MultiplicationThirtyRows.R13
public import MatrixCertificates.MultiplicationThirtyRows.R14
public import MatrixCertificates.MultiplicationThirtyRows.R15
public import MatrixCertificates.MultiplicationThirtyRows.R16
public import MatrixCertificates.MultiplicationThirtyRows.R17
public import MatrixCertificates.MultiplicationThirtyRows.R18
public import MatrixCertificates.MultiplicationThirtyRows.R19
public import MatrixCertificates.MultiplicationThirtyRows.R20
public import MatrixCertificates.MultiplicationThirtyRows.R21
public import MatrixCertificates.MultiplicationThirtyRows.R22
public import MatrixCertificates.MultiplicationThirtyRows.R23
public import MatrixCertificates.MultiplicationThirtyRows.R24
public import MatrixCertificates.MultiplicationThirtyRows.R25
public import MatrixCertificates.MultiplicationThirtyRows.R26
public import MatrixCertificates.MultiplicationThirtyRows.R27
public import MatrixCertificates.MultiplicationThirtyRows.R28
public import MatrixCertificates.MultiplicationThirtyRows.R29
public import MatrixCertificates.MultiplicationThirtyRows.R30

@[expose] public section

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic

theorem center (i : Fin 31) : chart cp i = fc i := by
  fin_cases i
  · exact center0
  · exact center1
  · exact center2
  · exact center3
  · exact center4
  · exact center5
  · exact center6
  · exact center7
  · exact center8
  · exact center9
  · exact center10
  · exact center11
  · exact center12
  · exact center13
  · exact center14
  · exact center15
  · exact center16
  · exact center17
  · exact center18
  · exact center19
  · exact center20
  · exact center21
  · exact center22
  · exact center23
  · exact center24
  · exact center25
  · exact center26
  · exact center27
  · exact center28
  · exact center29
  · exact center30
theorem jac (i : Fin 31) : (chart inputJet i).slope = ji i := by
  fin_cases i
  · exact jac0
  · exact jac1
  · exact jac2
  · exact jac3
  · exact jac4
  · exact jac5
  · exact jac6
  · exact jac7
  · exact jac8
  · exact jac9
  · exact jac10
  · exact jac11
  · exact jac12
  · exact jac13
  · exact jac14
  · exact jac15
  · exact jac16
  · exact jac17
  · exact jac18
  · exact jac19
  · exact jac20
  · exact jac21
  · exact jac22
  · exact jac23
  · exact jac24
  · exact jac25
  · exact jac26
  · exact jac27
  · exact jac28
  · exact jac29
  · exact jac30

end MultiplicationBudget.Degree30.Checks
