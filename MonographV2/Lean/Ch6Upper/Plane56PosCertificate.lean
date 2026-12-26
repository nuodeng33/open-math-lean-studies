module

public import Ch6Upper.Plane56PosDefect0
public import Ch6Upper.Plane56PosDefect1
public import Ch6Upper.Plane56PosDefect2
public import Ch6Upper.Plane56PosDefect3
public import Ch6Upper.Plane56PosDefect4

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
namespace Ch6Upper.Plane56.Pos
open Ch6Upper.Dyadic224

theorem verified :
    checkWeightedCert224 55 rawInverse errors vectors weights
      invNum 1 stepNum 1 errNum 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((rawInverse.length == 55) && (errors.length == 55) && (vectors.length == 55) &&
      (weights.length == 55) && (rawInverse.all (fun row => row.length == 55)) &&
      (vectors.all (fun col => col.length == 55))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 55 := hi
  interval_cases i
  · exact bounds00
  · exact bounds01
  · exact bounds02
  · exact bounds03
  · exact bounds04
  · exact bounds05
  · exact bounds06
  · exact bounds07
  · exact bounds08
  · exact bounds09
  · exact bounds10
  · exact bounds11
  · exact bounds12
  · exact bounds13
  · exact bounds14
  · exact bounds15
  · exact bounds16
  · exact bounds17
  · exact bounds18
  · exact bounds19
  · exact bounds20
  · exact bounds21
  · exact bounds22
  · exact bounds23
  · exact bounds24
  · exact bounds25
  · exact bounds26
  · exact bounds27
  · exact bounds28
  · exact bounds29
  · exact bounds30
  · exact bounds31
  · exact bounds32
  · exact bounds33
  · exact bounds34
  · exact bounds35
  · exact bounds36
  · exact bounds37
  · exact bounds38
  · exact bounds39
  · exact bounds40
  · exact bounds41
  · exact bounds42
  · exact bounds43
  · exact bounds44
  · exact bounds45
  · exact bounds46
  · exact bounds47
  · exact bounds48
  · exact bounds49
  · exact bounds50
  · exact bounds51
  · exact bounds52
  · exact bounds53
  · exact bounds54

#print axioms verified

end Ch6Upper.Plane56.Pos
