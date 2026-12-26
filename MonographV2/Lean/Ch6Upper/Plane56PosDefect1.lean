module

public import Ch6Upper.Plane56PosMatrix

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
namespace Ch6Upper.Plane56.Pos
open Ch6Upper.Dyadic224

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

theorem bounds19 :
    checkWeightedRow224 19 (listGetRowInt rawInverse 19) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds20 :
    checkWeightedRow224 20 (listGetRowInt rawInverse 20) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

theorem bounds21 :
    checkWeightedRow224 21 (listGetRowInt rawInverse 21) errors vectors
      weights invNum 1 stepNum 1 errNum 1 = true := by
  decide +kernel

#print axioms bounds21

end Ch6Upper.Plane56.Pos
