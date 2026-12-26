module

public import Ch6Upper.Plane56PosMatrix

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
namespace Ch6Upper.Plane56.Pos
open Ch6Upper.Dyadic224

theorem bounds22 :
    checkWeightedRow224 22 (listGetRowInt rawInverse 22) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds23 :
    checkWeightedRow224 23 (listGetRowInt rawInverse 23) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds24 :
    checkWeightedRow224 24 (listGetRowInt rawInverse 24) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds25 :
    checkWeightedRow224 25 (listGetRowInt rawInverse 25) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds26 :
    checkWeightedRow224 26 (listGetRowInt rawInverse 26) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds27 :
    checkWeightedRow224 27 (listGetRowInt rawInverse 27) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds28 :
    checkWeightedRow224 28 (listGetRowInt rawInverse 28) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds29 :
    checkWeightedRow224 29 (listGetRowInt rawInverse 29) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds30 :
    checkWeightedRow224 30 (listGetRowInt rawInverse 30) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds31 :
    checkWeightedRow224 31 (listGetRowInt rawInverse 31) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds32 :
    checkWeightedRow224 32 (listGetRowInt rawInverse 32) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

#print axioms bounds32

end Ch6Upper.Plane56.Pos
