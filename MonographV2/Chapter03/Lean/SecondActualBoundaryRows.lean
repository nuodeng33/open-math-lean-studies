module
public import SecondActualBoundaryPin

/-! With the last two tests discharged, six of the common rows form
a triangular chain. No symmetry or saturation of an ideal is required. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
open MultiplicationBudget.BReflection
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Common
variable {K : Type} [Field K]

theorem row0 (x : ℕ → K) (v : vanishes x) :
    11*x 7 = 0 := by
  have mem : 0x200000000000b ∈ coreRows := by decide +kernel
  have h := v _ mem
  have e : unpackSPoly 2502 0x200000000000b=[(34359738368,11)] := by decide +kernel
  rw [e] at h
  norm_num [evalSPoly,evalMKey] at h
  exact mul_eq_zero.mpr h

#print axioms row0

theorem row1 (x : ℕ → K) (v : vanishes x) :
    2*x 0^2 +
      5*x 0*x 1 +
      12*x 1^2 +
      1*x 3 +
      30*x 1*x 5 = 0 := by
  have mem : 0x800008001e0000000020000001000000000010000c00000000000840050000000000008002 ∈ coreRows := by decide +kernel
  have h := v _ mem
  have e : unpackSPoly 2502 0x800008001e0000000020000001000000000010000c00000000000840050000000000008002=[(2,2),(33,5),(64,12),(32768,1),(33554464,30)] := by decide +kernel
  rw [e] at h
  norm_num [evalSPoly,evalMKey] at h
  linear_combination h

#print axioms row1

theorem row2 (x : ℕ → K) (v : vanishes x) :
    9 +
      12*x 6 +
      22*x 0^3*x 6 +
      2*x 0^2*x 1*x 6 +
      22*x 0*x 1^2*x 6 +
      23*x 1^3*x 6 +
      2*x 0^2*x 7 +
      5*x 0*x 1*x 7 +
      12*x 1^2*x 7 +
      1*x 3*x 7 +
      30*x 1*x 8 = 0 := by
  have mem : 0x4000000008001e0002000020000001000200000010000c00020000000840050002000000008002000010000018001700001000001040160000100000088002000010000000c016000010000000000c0000000000000009 ∈ coreRows := by decide +kernel
  have h := v _ mem
  have e : unpackSPoly 2502 0x4000000008001e0002000020000001000200000010000c00020000000840050002000000008002000010000018001700001000001040160000100000088002000010000000c016000010000000000c0000000000000009=[(0,9),(1073741824,12),(1073741827,22),(1073741858,2),(1073741889,22),(1073741920,23),(34359738370,2),(34359738401,5),(34359738432,12),(34359771136,1),(1099511627808,30)] := by decide +kernel
  rw [e] at h
  norm_num [evalSPoly,evalMKey] at h
  linear_combination h

#print axioms row2

theorem row4 (x : ℕ → K) (v : vanishes x) :
    30 +
      9*x 6 +
      3*x 0^3*x 6 +
      20*x 0^2*x 7 +
      20*x 2*x 7 +
      2*x 5*x 8 = 0 := by
  have mem : 0x4000800000000200020000010000140002000000008014000010000000c0030000100000000009000000000000001e ∈ coreRows := by decide +kernel
  have h := v _ mem
  have e : unpackSPoly 2502 0x4000800000000200020000010000140002000000008014000010000000c0030000100000000009000000000000001e=[(0,30),(1073741824,9),(1073741827,3),(34359738370,20),(34359739392,20),(1099545182208,2)] := by decide +kernel
  rw [e] at h
  norm_num [evalSPoly,evalMKey] at h
  linear_combination h

#print axioms row4

theorem row5 (x : ℕ → K) (v : vanishes x) :
    9*x 0 +
      23*x 0^4 +
      29*x 0^2*x 2 +
      30*x 2^2 +
      10*x 5 +
      4*x 0^3*x 5 +
      2*x 4*x 5 = 0 := by
  have mem : 0x8400000002000000800000c004000000800000000a000000000200001e000000000100801d00000000000100170000000000004009 ∈ coreRows := by decide +kernel
  have h := v _ mem
  have e : unpackSPoly 2502 0x8400000002000000800000c004000000800000000a000000000200001e000000000100801d00000000000100170000000000004009=[(1,9),(4,23),(1026,29),(2048,30),(33554432,10),(33554435,4),(34603008,2)] := by decide +kernel
  rw [e] at h
  norm_num [evalSPoly,evalMKey] at h
  linear_combination h

#print axioms row5

theorem row6 (x : ℕ → K) (v : vanishes x) :
    22*x 0^2 +
      22*x 2 +
      27*x 5^2 +
      5*x 0^2*x 6 +
      30*x 0^5*x 6 +
      19*x 2*x 6 +
      9*x 0^3*x 2*x 6 +
      28*x 5^2*x 6 +
      27*x 0*x 7 +
      23*x 0^4*x 7 +
      29*x 0^2*x 2*x 7 +
      30*x 2^2*x 7 +
      20*x 5*x 7 +
      10*x 8 +
      4*x 0^3*x 8 +
      2*x 4*x 8 = 0 := by
  have mem : 0x40000400000002004000000000c004004000000000000a0002008000000014000200000200001e000200000100801d0002000000010017000200000000401b000011000000001c000010000100c0090000100001000013000010000001401e0000100000008005000001000000001b00000000010000160000000000008016 ∈ coreRows := by decide +kernel
  have h := v _ mem
  have e : unpackSPoly 2502 0x40000400000002004000000000c004004000000000000a0002008000000014000200000200001e000200000100801d0002000000010017000200000000401b000011000000001c000010000100c0090000100001000013000010000001401e0000100000008005000001000000001b00000000010000160000000000008016=[(2,22),(1024,22),(67108864,27),(1073741826,5),(1073741829,30),(1073742848,19),(1073742851,9),(1140850688,28),(34359738369,27),(34359738372,23),(34359739394,29),(34359740416,30),(34393292800,20),(1099511627776,10),(1099511627779,4),(1099512676352,2)] := by decide +kernel
  rw [e] at h
  norm_num [evalSPoly,evalMKey] at h
  linear_combination h

#print axioms row6
end Common
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
