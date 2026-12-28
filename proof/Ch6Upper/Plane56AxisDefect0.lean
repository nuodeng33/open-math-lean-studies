module

public import Ch6Upper.Plane56AxisMatrix

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 4300000
set_option exponentiation.threshold 512
namespace Ch6Upper.Plane56.Axis
open Ch6Upper.Dyadic224 Ch6Upper.CubicLine

theorem bounds00 :
    checkWeightedRow224 0 (listGetRowInt rawInverse 0) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds01 :
    checkWeightedRow224 1 (listGetRowInt rawInverse 1) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds02 :
    checkWeightedRow224 2 (listGetRowInt rawInverse 2) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds03 :
    checkWeightedRow224 3 (listGetRowInt rawInverse 3) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds04 :
    checkWeightedRow224 4 (listGetRowInt rawInverse 4) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds05 :
    checkWeightedRow224 5 (listGetRowInt rawInverse 5) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds06 :
    checkWeightedRow224 6 (listGetRowInt rawInverse 6) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds07 :
    checkWeightedRow224 7 (listGetRowInt rawInverse 7) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds08 :
    checkWeightedRow224 8 (listGetRowInt rawInverse 8) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds09 :
    checkWeightedRow224 9 (listGetRowInt rawInverse 9) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds10 :
    checkWeightedRow224 10 (listGetRowInt rawInverse 10) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds11 :
    checkWeightedRow224 11 (listGetRowInt rawInverse 11) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds12 :
    checkWeightedRow224 12 (listGetRowInt rawInverse 12) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds13 :
    checkWeightedRow224 13 (listGetRowInt rawInverse 13) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds14 :
    checkWeightedRow224 14 (listGetRowInt rawInverse 14) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds15 :
    checkWeightedRow224 15 (listGetRowInt rawInverse 15) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds16 :
    checkWeightedRow224 16 (listGetRowInt rawInverse 16) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds17 :
    checkWeightedRow224 17 (listGetRowInt rawInverse 17) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds18 :
    checkWeightedRow224 18 (listGetRowInt rawInverse 18) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

#print axioms bounds18

end Ch6Upper.Plane56.Axis
