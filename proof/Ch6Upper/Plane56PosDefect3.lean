module

public import Ch6Upper.Plane56PosMatrix

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
namespace Ch6Upper.Plane56.Pos
open Ch6Upper.Dyadic224

theorem bounds33 :
    checkWeightedRow224 33 (listGetRowInt rawInverse 33) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds34 :
    checkWeightedRow224 34 (listGetRowInt rawInverse 34) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds35 :
    checkWeightedRow224 35 (listGetRowInt rawInverse 35) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds36 :
    checkWeightedRow224 36 (listGetRowInt rawInverse 36) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds37 :
    checkWeightedRow224 37 (listGetRowInt rawInverse 37) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds38 :
    checkWeightedRow224 38 (listGetRowInt rawInverse 38) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds39 :
    checkWeightedRow224 39 (listGetRowInt rawInverse 39) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds40 :
    checkWeightedRow224 40 (listGetRowInt rawInverse 40) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds41 :
    checkWeightedRow224 41 (listGetRowInt rawInverse 41) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds42 :
    checkWeightedRow224 42 (listGetRowInt rawInverse 42) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds43 :
    checkWeightedRow224 43 (listGetRowInt rawInverse 43) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

#print axioms bounds43

end Ch6Upper.Plane56.Pos
