import SevenNormThenRingPilot
import SevenOriginalResidual

-- SevenDirectCubeNVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeNRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[0]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeNRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[1]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 9) := by
  change v 16 = _
  have h16 := hg 16 (.input 16) (by decide +kernel)
  simp only [graphOpReal] at h16
  simp only [h16]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeNRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[2]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 9) := by
  change v 15 = _
  have h15 := hg 15 (.input 15) (by decide +kernel)
  simp only [graphOpReal] at h15
  simp only [h15]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeNRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[3]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 9) := by
  change v 107 = _
  have h107 := hg 107 (.mul 13 88) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h13 := hg 13 (.input 13) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h107 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h13 h5 h4 h0
  simp only [h107,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h13,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubeNRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[4]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 9) := by
  change v 14 = _
  have h14 := hg 14 (.input 14) (by decide +kernel)
  simp only [graphOpReal] at h14
  simp only [h14]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeNRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[5]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 9) := by
  change v 108 = _
  have h108 := hg 108 (.mul 4 13) (by decide +kernel)
  have h13 := hg 13 (.input 13) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h108 h13 h4
  simp only [h108,h13,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeNRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[6]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 9) := by
  change v 109 = _
  have h109 := hg 109 (.mul 0 13) (by decide +kernel)
  have h13 := hg 13 (.input 13) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h109 h13 h0
  simp only [h109,h13,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeNRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[7]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeNRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitN[8]! v = sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 9) := by
  change v 13 = _
  have h13 := hg 13 (.input 13) (by decide +kernel)
  simp only [graphOpReal] at h13
  simp only [h13]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeNActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=9) sevenCubeLitN v =
      (fun i : Fin 9 => sevenN (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeNRow00 x v hg
  · exact sevenCubeNRow01 x v hg
  · exact sevenCubeNRow02 x v hg
  · exact sevenCubeNRow03 x v hg
  · exact sevenCubeNRow04 x v hg
  · exact sevenCubeNRow05 x v hg
  · exact sevenCubeNRow06 x v hg
  · exact sevenCubeNRow07 x v hg
  · exact sevenCubeNRow08 x v hg

#print axioms sevenCubeNActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeKVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeKRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[0]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeKRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[1]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 9) := by
  change v 20 = _
  have h20 := hg 20 (.input 20) (by decide +kernel)
  simp only [graphOpReal] at h20
  simp only [h20]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeKRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[2]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 9) := by
  change v 19 = _
  have h19 := hg 19 (.input 19) (by decide +kernel)
  simp only [graphOpReal] at h19
  simp only [h19]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeKRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[3]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 9) := by
  change v 110 = _
  have h110 := hg 110 (.mul 17 88) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h17 := hg 17 (.input 17) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h110 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h17 h5 h4 h0
  simp only [h110,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h17,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubeKRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[4]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 9) := by
  change v 18 = _
  have h18 := hg 18 (.input 18) (by decide +kernel)
  simp only [graphOpReal] at h18
  simp only [h18]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeKRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[5]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 9) := by
  change v 111 = _
  have h111 := hg 111 (.mul 4 17) (by decide +kernel)
  have h17 := hg 17 (.input 17) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h111 h17 h4
  simp only [h111,h17,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeKRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[6]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 9) := by
  change v 112 = _
  have h112 := hg 112 (.mul 0 17) (by decide +kernel)
  have h17 := hg 17 (.input 17) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h112 h17 h0
  simp only [h112,h17,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeKRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[7]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeKRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitK[8]! v = sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 9) := by
  change v 17 = _
  have h17 := hg 17 (.input 17) (by decide +kernel)
  simp only [graphOpReal] at h17
  simp only [h17]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeKActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=9) sevenCubeLitK v =
      (fun i : Fin 9 => sevenK (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeKRow00 x v hg
  · exact sevenCubeKRow01 x v hg
  · exact sevenCubeKRow02 x v hg
  · exact sevenCubeKRow03 x v hg
  · exact sevenCubeKRow04 x v hg
  · exact sevenCubeKRow05 x v hg
  · exact sevenCubeKRow06 x v hg
  · exact sevenCubeKRow07 x v hg
  · exact sevenCubeKRow08 x v hg

#print axioms sevenCubeKActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeOVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeORow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[0]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 13) := by
  change v 28 = _
  have h28 := hg 28 (.input 28) (by decide +kernel)
  simp only [graphOpReal] at h28
  simp only [h28]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[1]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 13) := by
  change v 27 = _
  have h27 := hg 27 (.input 27) (by decide +kernel)
  simp only [graphOpReal] at h27
  simp only [h27]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[2]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 13) := by
  change v 26 = _
  have h26 := hg 26 (.input 26) (by decide +kernel)
  simp only [graphOpReal] at h26
  simp only [h26]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[3]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 13) := by
  change v 906 = _
  have h906 := hg 906 (.add 897 900) (by decide +kernel)
  have h900 := hg 900 (.mul 3 23) (by decide +kernel)
  have h897 := hg 897 (.mul 24 88) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h24 := hg 24 (.input 24) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h3 := hg 3 (.input 3) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h906 h900 h897 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h24 h23 h5 h4 h3 h0
  simp only [h906,h900,h897,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h24,h23,h5,h4,h3,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[4]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 13) := by
  change v 25 = _
  have h25 := hg 25 (.input 25) (by decide +kernel)
  simp only [graphOpReal] at h25
  simp only [h25]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[5]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 13) := by
  change v 907 = _
  have h907 := hg 907 (.add 898 901) (by decide +kernel)
  have h901 := hg 901 (.mul 2 23) (by decide +kernel)
  have h898 := hg 898 (.mul 4 24) (by decide +kernel)
  have h24 := hg 24 (.input 24) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h907 h901 h898 h24 h23 h4 h2
  simp only [h907,h901,h898,h24,h23,h4,h2]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[6]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 13) := by
  change v 908 = _
  have h908 := hg 908 (.add 899 902) (by decide +kernel)
  have h902 := hg 902 (.mul 1 23) (by decide +kernel)
  have h899 := hg 899 (.mul 0 24) (by decide +kernel)
  have h24 := hg 24 (.input 24) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h1 := hg 1 (.input 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h908 h902 h899 h24 h23 h1 h0
  simp only [h908,h902,h899,h24,h23,h1,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[7]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 13) := by
  change v 903 = _
  have h903 := hg 903 (.mul 23 92) (by decide +kernel)
  have h92 := hg 92 (.add 90 91) (by decide +kernel)
  have h91 := hg 91 (.mul 4 78) (by decide +kernel)
  have h90 := hg 90 (.add 88 89) (by decide +kernel)
  have h89 := hg 89 (.mul 0 83) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h903 h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h38 h23 h5 h4 h0
  simp only [h903,h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h38,h23,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubeORow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[8]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 13) := by
  change v 24 = _
  have h24 := hg 24 (.input 24) (by decide +kernel)
  simp only [graphOpReal] at h24
  simp only [h24]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeORow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[9]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (9:Fin 13) := by
  change v 904 = _
  have h904 := hg 904 (.mul 23 93) (by decide +kernel)
  have h93 := hg 93 (.add 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h904 h93 h83 h82 h81 h80 h79 h23 h5 h4
  simp only [h904,h93,h83,h82,h81,h80,h79,h23,h5,h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubeORow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[10]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (10:Fin 13) := by
  change v 905 = _
  have h905 := hg 905 (.mul 23 94) (by decide +kernel)
  have h94 := hg 94 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h905 h94 h78 h77 h76 h75 h23 h0
  simp only [h905,h94,h78,h77,h76,h75,h23,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubeORow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[11]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitO,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeORow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitO[12]! v = sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) (12:Fin 13) := by
  change v 23 = _
  have h23 := hg 23 (.input 23) (by decide +kernel)
  simp only [graphOpReal] at h23
  simp only [h23]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeOActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=13) sevenCubeLitO v =
      (fun i : Fin 13 => sevenO (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeORow00 x v hg
  · exact sevenCubeORow01 x v hg
  · exact sevenCubeORow02 x v hg
  · exact sevenCubeORow03 x v hg
  · exact sevenCubeORow04 x v hg
  · exact sevenCubeORow05 x v hg
  · exact sevenCubeORow06 x v hg
  · exact sevenCubeORow07 x v hg
  · exact sevenCubeORow08 x v hg
  · exact sevenCubeORow09 x v hg
  · exact sevenCubeORow10 x v hg
  · exact sevenCubeORow11 x v hg
  · exact sevenCubeORow12 x v hg

#print axioms sevenCubeOActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubePVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubePRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[0]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 13) := by
  change v 34 = _
  have h34 := hg 34 (.input 34) (by decide +kernel)
  simp only [graphOpReal] at h34
  simp only [h34]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[1]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 13) := by
  change v 33 = _
  have h33 := hg 33 (.input 33) (by decide +kernel)
  simp only [graphOpReal] at h33
  simp only [h33]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[2]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 13) := by
  change v 32 = _
  have h32 := hg 32 (.input 32) (by decide +kernel)
  simp only [graphOpReal] at h32
  simp only [h32]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[3]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 13) := by
  change v 966 = _
  have h966 := hg 966 (.add 957 960) (by decide +kernel)
  have h960 := hg 960 (.mul 3 29) (by decide +kernel)
  have h957 := hg 957 (.mul 30 88) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h30 := hg 30 (.input 30) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h3 := hg 3 (.input 3) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h966 h960 h957 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h30 h29 h5 h4 h3 h0
  simp only [h966,h960,h957,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h30,h29,h5,h4,h3,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[4]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 13) := by
  change v 31 = _
  have h31 := hg 31 (.input 31) (by decide +kernel)
  simp only [graphOpReal] at h31
  simp only [h31]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[5]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 13) := by
  change v 967 = _
  have h967 := hg 967 (.add 958 961) (by decide +kernel)
  have h961 := hg 961 (.mul 2 29) (by decide +kernel)
  have h958 := hg 958 (.mul 4 30) (by decide +kernel)
  have h30 := hg 30 (.input 30) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h967 h961 h958 h30 h29 h4 h2
  simp only [h967,h961,h958,h30,h29,h4,h2]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[6]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 13) := by
  change v 968 = _
  have h968 := hg 968 (.add 959 962) (by decide +kernel)
  have h962 := hg 962 (.mul 1 29) (by decide +kernel)
  have h959 := hg 959 (.mul 0 30) (by decide +kernel)
  have h30 := hg 30 (.input 30) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h1 := hg 1 (.input 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h968 h962 h959 h30 h29 h1 h0
  simp only [h968,h962,h959,h30,h29,h1,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[7]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 13) := by
  change v 963 = _
  have h963 := hg 963 (.mul 29 92) (by decide +kernel)
  have h92 := hg 92 (.add 90 91) (by decide +kernel)
  have h91 := hg 91 (.mul 4 78) (by decide +kernel)
  have h90 := hg 90 (.add 88 89) (by decide +kernel)
  have h89 := hg 89 (.mul 0 83) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h963 h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h38 h29 h5 h4 h0
  simp only [h963,h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h38,h29,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubePRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[8]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 13) := by
  change v 30 = _
  have h30 := hg 30 (.input 30) (by decide +kernel)
  simp only [graphOpReal] at h30
  simp only [h30]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[9]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (9:Fin 13) := by
  change v 964 = _
  have h964 := hg 964 (.mul 29 93) (by decide +kernel)
  have h93 := hg 93 (.add 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h964 h93 h83 h82 h81 h80 h79 h29 h5 h4
  simp only [h964,h93,h83,h82,h81,h80,h79,h29,h5,h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubePRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[10]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (10:Fin 13) := by
  change v 965 = _
  have h965 := hg 965 (.mul 29 94) (by decide +kernel)
  have h94 := hg 94 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h965 h94 h78 h77 h76 h75 h29 h0
  simp only [h965,h94,h78,h77,h76,h75,h29,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubePRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[11]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitP,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubePRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitP[12]! v = sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) (12:Fin 13) := by
  change v 29 = _
  have h29 := hg 29 (.input 29) (by decide +kernel)
  simp only [graphOpReal] at h29
  simp only [h29]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubePActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=13) sevenCubeLitP v =
      (fun i : Fin 13 => sevenP (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubePRow00 x v hg
  · exact sevenCubePRow01 x v hg
  · exact sevenCubePRow02 x v hg
  · exact sevenCubePRow03 x v hg
  · exact sevenCubePRow04 x v hg
  · exact sevenCubePRow05 x v hg
  · exact sevenCubePRow06 x v hg
  · exact sevenCubePRow07 x v hg
  · exact sevenCubePRow08 x v hg
  · exact sevenCubePRow09 x v hg
  · exact sevenCubePRow10 x v hg
  · exact sevenCubePRow11 x v hg
  · exact sevenCubePRow12 x v hg

#print axioms sevenCubePActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeMMVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeMMRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[0]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (0:ℕ) := by
  change v 114 = _
  have h114 := hg 114 (.mul 37 113) (by decide +kernel)
  have h113 := hg 113 (.mul 9 9) (by decide +kernel)
  simp only [graphOpReal] at h114 h113
  simp only [h114,h113]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[1]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitMM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeMMRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[2]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (2:ℕ) := by
  change v 151 = _
  have h151 := hg 151 (.add 117 118) (by decide +kernel)
  have h118 := hg 118 (.add 113 117) (by decide +kernel)
  have h117 := hg 117 (.mul 37 116) (by decide +kernel)
  have h116 := hg 116 (.mul 9 104) (by decide +kernel)
  have h113 := hg 113 (.mul 9 9) (by decide +kernel)
  simp only [graphOpReal] at h151 h118 h117 h116 h113
  simp only [h151,h118,h117,h116,h113]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[3]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (3:ℕ) := by
  change v 132 = _
  have h132 := hg 132 (.add 115 115) (by decide +kernel)
  have h115 := hg 115 (.mul 8 9) (by decide +kernel)
  simp only [graphOpReal] at h132 h115
  simp only [h132,h115]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[4]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (4:ℕ) := by
  change v 195 = _
  have h195 := hg 195 (.add 121 156) (by decide +kernel)
  have h156 := hg 156 (.add 150 155) (by decide +kernel)
  have h155 := hg 155 (.mul 37 153) (by decide +kernel)
  have h153 := hg 153 (.mul 104 104) (by decide +kernel)
  have h150 := hg 150 (.add 116 134) (by decide +kernel)
  have h134 := hg 134 (.add 122 133) (by decide +kernel)
  have h133 := hg 133 (.mul 8 8) (by decide +kernel)
  have h122 := hg 122 (.add 116 121) (by decide +kernel)
  have h121 := hg 121 (.mul 37 120) (by decide +kernel)
  have h120 := hg 120 (.mul 9 105) (by decide +kernel)
  have h116 := hg 116 (.mul 9 104) (by decide +kernel)
  simp only [graphOpReal] at h195 h156 h155 h153 h150 h134 h133 h122 h121 h120 h116
  simp only [h195,h156,h155,h153,h150,h134,h133,h122,h121,h120,h116]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[5]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (5:ℕ) := by
  change v 177 = _
  have h177 := hg 177 (.add 119 152) (by decide +kernel)
  have h152 := hg 152 (.add 135 136) (by decide +kernel)
  have h136 := hg 136 (.add 119 135) (by decide +kernel)
  have h135 := hg 135 (.mul 8 104) (by decide +kernel)
  have h119 := hg 119 (.mul 7 9) (by decide +kernel)
  simp only [graphOpReal] at h177 h152 h136 h135 h119
  simp only [h177,h152,h136,h135,h119]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[6]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (6:ℕ) := by
  change v 234 = _
  have h234 := hg 234 (.add 125 198) (by decide +kernel)
  have h198 := hg 198 (.add 161 194) (by decide +kernel)
  have h194 := hg 194 (.add 120 178) (by decide +kernel)
  have h178 := hg 178 (.add 137 162) (by decide +kernel)
  have h162 := hg 162 (.add 154 161) (by decide +kernel)
  have h161 := hg 161 (.mul 37 159) (by decide +kernel)
  have h159 := hg 159 (.mul 104 105) (by decide +kernel)
  have h154 := hg 154 (.add 138 153) (by decide +kernel)
  have h153 := hg 153 (.mul 104 104) (by decide +kernel)
  have h138 := hg 138 (.add 126 137) (by decide +kernel)
  have h137 := hg 137 (.mul 7 8) (by decide +kernel)
  have h126 := hg 126 (.add 120 125) (by decide +kernel)
  have h125 := hg 125 (.mul 37 124) (by decide +kernel)
  have h124 := hg 124 (.mul 9 92) (by decide +kernel)
  have h120 := hg 120 (.mul 9 105) (by decide +kernel)
  simp only [graphOpReal] at h234 h198 h194 h178 h162 h161 h159 h154 h153 h138 h137 h126 h125 h124 h120
  simp only [h234,h198,h194,h178,h162,h161,h159,h154,h153,h138,h137,h126,h125,h124,h120]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[7]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (7:ℕ) := by
  change v 218 = _
  have h218 := hg 218 (.add 123 196) (by decide +kernel)
  have h196 := hg 196 (.add 139 179) (by decide +kernel)
  have h179 := hg 179 (.add 157 158) (by decide +kernel)
  have h158 := hg 158 (.add 140 157) (by decide +kernel)
  have h157 := hg 157 (.mul 7 104) (by decide +kernel)
  have h140 := hg 140 (.add 123 139) (by decide +kernel)
  have h139 := hg 139 (.mul 8 105) (by decide +kernel)
  have h123 := hg 123 (.mul 9 106) (by decide +kernel)
  simp only [graphOpReal] at h218 h196 h179 h158 h157 h140 h139 h123
  simp only [h218,h196,h179,h158,h157,h140,h139,h123]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[9]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (9:ℕ) := by
  change v 254 = _
  have h254 := hg 254 (.add 127 235) (by decide +kernel)
  have h235 := hg 235 (.add 143 220) (by decide +kernel)
  have h220 := hg 220 (.add 163 199) (by decide +kernel)
  have h199 := hg 199 (.add 182 183) (by decide +kernel)
  have h183 := hg 183 (.add 164 182) (by decide +kernel)
  have h182 := hg 182 (.mul 7 105) (by decide +kernel)
  have h164 := hg 164 (.add 144 163) (by decide +kernel)
  have h163 := hg 163 (.mul 104 106) (by decide +kernel)
  have h144 := hg 144 (.add 127 143) (by decide +kernel)
  have h143 := hg 143 (.mul 8 92) (by decide +kernel)
  have h127 := hg 127 (.mul 6 9) (by decide +kernel)
  simp only [graphOpReal] at h254 h235 h220 h199 h183 h182 h164 h163 h144 h143 h127
  simp only [h254,h235,h220,h199,h183,h182,h164,h163,h144,h143,h127]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[10]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (10:ℕ) := by
  change v 271 = _
  have h271 := hg 271 (.add 173 267) (by decide +kernel)
  have h267 := hg 267 (.add 128 255) (by decide +kernel)
  have h255 := hg 255 (.add 145 240) (by decide +kernel)
  have h240 := hg 240 (.add 208 236) (by decide +kernel)
  have h236 := hg 236 (.add 165 221) (by decide +kernel)
  have h221 := hg 221 (.add 184 209) (by decide +kernel)
  have h209 := hg 209 (.add 201 208) (by decide +kernel)
  have h208 := hg 208 (.mul 37 206) (by decide +kernel)
  have h206 := hg 206 (.mul 92 105) (by decide +kernel)
  have h201 := hg 201 (.add 185 200) (by decide +kernel)
  have h200 := hg 200 (.mul 105 105) (by decide +kernel)
  have h185 := hg 185 (.add 174 184) (by decide +kernel)
  have h184 := hg 184 (.mul 7 106) (by decide +kernel)
  have h174 := hg 174 (.add 166 173) (by decide +kernel)
  have h173 := hg 173 (.mul 37 171) (by decide +kernel)
  have h171 := hg 171 (.mul 93 104) (by decide +kernel)
  have h166 := hg 166 (.add 146 165) (by decide +kernel)
  have h165 := hg 165 (.mul 92 104) (by decide +kernel)
  have h146 := hg 146 (.add 128 145) (by decide +kernel)
  have h145 := hg 145 (.mul 6 8) (by decide +kernel)
  have h128 := hg 128 (.mul 9 93) (by decide +kernel)
  simp only [graphOpReal] at h271 h267 h255 h240 h236 h221 h209 h208 h206 h201 h200 h185 h184 h174 h173 h171 h166 h165 h146 h145 h128
  simp only [h271,h267,h255,h240,h236,h221,h209,h208,h206,h201,h200,h185,h184,h174,h173,h171,h166,h165,h146,h145,h128]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[11]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (11:ℕ) := by
  change v 285 = _
  have h285 := hg 285 (.add 131 269) (by decide +kernel)
  have h269 := hg 269 (.add 147 256) (by decide +kernel)
  have h256 := hg 256 (.add 169 238) (by decide +kernel)
  have h238 := hg 238 (.add 186 222) (by decide +kernel)
  have h222 := hg 222 (.add 204 205) (by decide +kernel)
  have h205 := hg 205 (.add 187 204) (by decide +kernel)
  have h204 := hg 204 (.mul 105 106) (by decide +kernel)
  have h187 := hg 187 (.add 170 186) (by decide +kernel)
  have h186 := hg 186 (.mul 7 92) (by decide +kernel)
  have h170 := hg 170 (.add 148 169) (by decide +kernel)
  have h169 := hg 169 (.mul 6 104) (by decide +kernel)
  have h148 := hg 148 (.add 131 147) (by decide +kernel)
  have h147 := hg 147 (.mul 8 93) (by decide +kernel)
  have h131 := hg 131 (.mul 9 94) (by decide +kernel)
  simp only [graphOpReal] at h285 h269 h256 h238 h222 h205 h204 h187 h186 h170 h169 h148 h147 h131
  simp only [h285,h269,h256,h238,h222,h205,h204,h187,h186,h170,h169,h148,h147,h131]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[12]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (12:ℕ) := by
  change v 286 = _
  have h286 := hg 286 (.add 149 274) (by decide +kernel)
  have h274 := hg 274 (.add 214 270) (by decide +kernel)
  have h270 := hg 270 (.add 171 257) (by decide +kernel)
  have h257 := hg 257 (.add 188 245) (by decide +kernel)
  have h245 := hg 245 (.add 239 244) (by decide +kernel)
  have h244 := hg 244 (.mul 37 242) (by decide +kernel)
  have h242 := hg 242 (.mul 92 92) (by decide +kernel)
  have h239 := hg 239 (.add 206 224) (by decide +kernel)
  have h224 := hg 224 (.add 215 223) (by decide +kernel)
  have h223 := hg 223 (.mul 106 106) (by decide +kernel)
  have h215 := hg 215 (.add 207 214) (by decide +kernel)
  have h214 := hg 214 (.mul 37 212) (by decide +kernel)
  have h212 := hg 212 (.mul 93 105) (by decide +kernel)
  have h207 := hg 207 (.add 189 206) (by decide +kernel)
  have h206 := hg 206 (.mul 92 105) (by decide +kernel)
  have h189 := hg 189 (.add 172 188) (by decide +kernel)
  have h188 := hg 188 (.mul 6 7) (by decide +kernel)
  have h172 := hg 172 (.add 149 171) (by decide +kernel)
  have h171 := hg 171 (.mul 93 104) (by decide +kernel)
  have h149 := hg 149 (.mul 8 94) (by decide +kernel)
  simp only [graphOpReal] at h286 h274 h270 h257 h245 h244 h242 h239 h224 h223 h215 h214 h212 h207 h206 h189 h188 h172 h171 h149
  simp only [h286,h274,h270,h257,h245,h244,h242,h239,h224,h223,h215,h214,h212,h207,h206,h189,h188,h172,h171,h149]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[13]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (13:ℕ) := by
  change v 296 = _
  have h296 := hg 296 (.add 9 287) (by decide +kernel)
  have h287 := hg 287 (.add 175 272) (by decide +kernel)
  have h272 := hg 272 (.add 190 258) (by decide +kernel)
  have h258 := hg 258 (.add 210 241) (by decide +kernel)
  have h241 := hg 241 (.add 225 226) (by decide +kernel)
  have h226 := hg 226 (.add 211 225) (by decide +kernel)
  have h225 := hg 225 (.mul 92 106) (by decide +kernel)
  have h211 := hg 211 (.add 191 210) (by decide +kernel)
  have h210 := hg 210 (.mul 6 105) (by decide +kernel)
  have h191 := hg 191 (.add 176 190) (by decide +kernel)
  have h190 := hg 190 (.mul 7 93) (by decide +kernel)
  have h176 := hg 176 (.add 9 175) (by decide +kernel)
  have h175 := hg 175 (.mul 94 104) (by decide +kernel)
  simp only [graphOpReal] at h296 h287 h272 h258 h241 h226 h225 h211 h210 h191 h190 h176 h175
  simp only [h296,h287,h272,h258,h241,h226,h225,h211,h210,h191,h190,h176,h175]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[14]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (14:ℕ) := by
  change v 297 = _
  have h297 := hg 297 (.add 8 288) (by decide +kernel)
  have h288 := hg 288 (.add 192 277) (by decide +kernel)
  have h277 := hg 277 (.add 250 273) (by decide +kernel)
  have h273 := hg 273 (.add 212 259) (by decide +kernel)
  have h259 := hg 259 (.add 227 251) (by decide +kernel)
  have h251 := hg 251 (.add 243 250) (by decide +kernel)
  have h250 := hg 250 (.mul 37 248) (by decide +kernel)
  have h248 := hg 248 (.mul 92 93) (by decide +kernel)
  have h243 := hg 243 (.add 228 242) (by decide +kernel)
  have h242 := hg 242 (.mul 92 92) (by decide +kernel)
  have h228 := hg 228 (.add 213 227) (by decide +kernel)
  have h227 := hg 227 (.mul 6 106) (by decide +kernel)
  have h213 := hg 213 (.add 193 212) (by decide +kernel)
  have h212 := hg 212 (.mul 93 105) (by decide +kernel)
  have h193 := hg 193 (.add 8 192) (by decide +kernel)
  have h192 := hg 192 (.mul 7 94) (by decide +kernel)
  simp only [graphOpReal] at h297 h288 h277 h273 h259 h251 h250 h248 h243 h242 h228 h227 h213 h212 h193 h192
  simp only [h297,h288,h277,h273,h259,h251,h250,h248,h243,h242,h228,h227,h213,h212,h193,h192]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[15]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (15:ℕ) := by
  change v 298 = _
  have h298 := hg 298 (.add 104 289) (by decide +kernel)
  have h289 := hg 289 (.add 216 275) (by decide +kernel)
  have h275 := hg 275 (.add 229 260) (by decide +kernel)
  have h260 := hg 260 (.add 246 247) (by decide +kernel)
  have h247 := hg 247 (.add 230 246) (by decide +kernel)
  have h246 := hg 246 (.mul 6 92) (by decide +kernel)
  have h230 := hg 230 (.add 217 229) (by decide +kernel)
  have h229 := hg 229 (.mul 93 106) (by decide +kernel)
  have h217 := hg 217 (.add 104 216) (by decide +kernel)
  have h216 := hg 216 (.mul 94 105) (by decide +kernel)
  simp only [graphOpReal] at h298 h289 h275 h260 h247 h246 h230 h229 h217 h216
  simp only [h298,h289,h275,h260,h247,h246,h230,h229,h217,h216]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[16]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (16:ℕ) := by
  change v 299 = _
  have h299 := hg 299 (.add 7 290) (by decide +kernel)
  have h290 := hg 290 (.add 231 282) (by decide +kernel)
  have h282 := hg 282 (.add 276 281) (by decide +kernel)
  have h281 := hg 281 (.mul 37 279) (by decide +kernel)
  have h279 := hg 279 (.mul 93 93) (by decide +kernel)
  have h276 := hg 276 (.add 248 262) (by decide +kernel)
  have h262 := hg 262 (.add 249 261) (by decide +kernel)
  have h261 := hg 261 (.mul 6 6) (by decide +kernel)
  have h249 := hg 249 (.add 232 248) (by decide +kernel)
  have h248 := hg 248 (.mul 92 93) (by decide +kernel)
  have h232 := hg 232 (.add 7 231) (by decide +kernel)
  have h231 := hg 231 (.mul 94 106) (by decide +kernel)
  simp only [graphOpReal] at h299 h290 h282 h281 h279 h276 h262 h261 h249 h248 h232 h231
  simp only [h299,h290,h282,h281,h279,h276,h262,h261,h249,h248,h232,h231]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[17]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (17:ℕ) := by
  change v 300 = _
  have h300 := hg 300 (.add 105 291) (by decide +kernel)
  have h291 := hg 291 (.add 252 278) (by decide +kernel)
  have h278 := hg 278 (.add 263 264) (by decide +kernel)
  have h264 := hg 264 (.add 253 263) (by decide +kernel)
  have h263 := hg 263 (.mul 6 93) (by decide +kernel)
  have h253 := hg 253 (.add 105 252) (by decide +kernel)
  have h252 := hg 252 (.mul 92 94) (by decide +kernel)
  simp only [graphOpReal] at h300 h291 h278 h264 h263 h253 h252
  simp only [h300,h291,h278,h264,h263,h253,h252]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[18]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (18:ℕ) := by
  change v 301 = _
  have h301 := hg 301 (.add 106 292) (by decide +kernel)
  have h292 := hg 292 (.add 265 280) (by decide +kernel)
  have h280 := hg 280 (.add 266 279) (by decide +kernel)
  have h279 := hg 279 (.mul 93 93) (by decide +kernel)
  have h266 := hg 266 (.add 106 265) (by decide +kernel)
  have h265 := hg 265 (.mul 6 94) (by decide +kernel)
  simp only [graphOpReal] at h301 h292 h280 h279 h266 h265
  simp only [h301,h292,h280,h279,h266,h265]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow19 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[19]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (19:ℕ) := by
  change v 302 = _
  have h302 := hg 302 (.add 92 293) (by decide +kernel)
  have h293 := hg 293 (.add 283 284) (by decide +kernel)
  have h284 := hg 284 (.add 92 283) (by decide +kernel)
  have h283 := hg 283 (.mul 93 94) (by decide +kernel)
  simp only [graphOpReal] at h302 h293 h284 h283
  simp only [h302,h293,h284,h283]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[20]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (20:ℕ) := by
  change v 303 = _
  have h303 := hg 303 (.add 6 295) (by decide +kernel)
  have h295 := hg 295 (.add 6 294) (by decide +kernel)
  have h294 := hg 294 (.mul 94 94) (by decide +kernel)
  simp only [graphOpReal] at h303 h295 h294
  simp only [h303,h295,h294]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow21 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[21]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (21:ℕ) := by
  change v 304 = _
  have h304 := hg 304 (.add 93 93) (by decide +kernel)
  simp only [graphOpReal] at h304
  simp only [h304]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow22 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[22]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (22:ℕ) := by
  change v 305 = _
  have h305 := hg 305 (.add 94 94) (by decide +kernel)
  simp only [graphOpReal] at h305
  simp only [h305]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeMMRow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[23]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (23:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitMM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeMMRow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[24]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) (24:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitMM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeMMActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=25) sevenCubeLitMM v =
      (fun i : Fin 25 => convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=13) sevenCubeLitM v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeMMRow00 x v hg
  · exact sevenCubeMMRow01 x v hg
  · exact sevenCubeMMRow02 x v hg
  · exact sevenCubeMMRow03 x v hg
  · exact sevenCubeMMRow04 x v hg
  · exact sevenCubeMMRow05 x v hg
  · exact sevenCubeMMRow06 x v hg
  · exact sevenCubeMMRow07 x v hg
  · exact sevenCubeMM8Actual x v hg
  · exact sevenCubeMMRow09 x v hg
  · exact sevenCubeMMRow10 x v hg
  · exact sevenCubeMMRow11 x v hg
  · exact sevenCubeMMRow12 x v hg
  · exact sevenCubeMMRow13 x v hg
  · exact sevenCubeMMRow14 x v hg
  · exact sevenCubeMMRow15 x v hg
  · exact sevenCubeMMRow16 x v hg
  · exact sevenCubeMMRow17 x v hg
  · exact sevenCubeMMRow18 x v hg
  · exact sevenCubeMMRow19 x v hg
  · exact sevenCubeMMRow20 x v hg
  · exact sevenCubeMMRow21 x v hg
  · exact sevenCubeMMRow22 x v hg
  · exact sevenCubeMMRow23 x v hg
  · exact sevenCubeMMRow24 x v hg

#print axioms sevenCubeMMActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeNNVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeNNRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[0]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (0:ℕ) := by
  change v 307 = _
  have h307 := hg 307 (.mul 37 306) (by decide +kernel)
  have h306 := hg 306 (.mul 16 16) (by decide +kernel)
  simp only [graphOpReal] at h307 h306
  simp only [h307,h306]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[1]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitNN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeNNRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[2]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (2:ℕ) := by
  change v 330 = _
  have h330 := hg 330 (.add 310 311) (by decide +kernel)
  have h311 := hg 311 (.add 306 310) (by decide +kernel)
  have h310 := hg 310 (.mul 37 309) (by decide +kernel)
  have h309 := hg 309 (.mul 16 107) (by decide +kernel)
  have h306 := hg 306 (.mul 16 16) (by decide +kernel)
  simp only [graphOpReal] at h330 h311 h310 h309 h306
  simp only [h330,h311,h310,h309,h306]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[3]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (3:ℕ) := by
  change v 318 = _
  have h318 := hg 318 (.add 308 308) (by decide +kernel)
  have h308 := hg 308 (.mul 15 16) (by decide +kernel)
  simp only [graphOpReal] at h318 h308
  simp only [h318,h308]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[4]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (4:ℕ) := by
  change v 356 = _
  have h356 := hg 356 (.add 314 335) (by decide +kernel)
  have h335 := hg 335 (.add 329 334) (by decide +kernel)
  have h334 := hg 334 (.mul 37 332) (by decide +kernel)
  have h332 := hg 332 (.mul 107 107) (by decide +kernel)
  have h329 := hg 329 (.add 309 320) (by decide +kernel)
  have h320 := hg 320 (.add 315 319) (by decide +kernel)
  have h319 := hg 319 (.mul 15 15) (by decide +kernel)
  have h315 := hg 315 (.add 309 314) (by decide +kernel)
  have h314 := hg 314 (.mul 37 313) (by decide +kernel)
  have h313 := hg 313 (.mul 16 108) (by decide +kernel)
  have h309 := hg 309 (.mul 16 107) (by decide +kernel)
  simp only [graphOpReal] at h356 h335 h334 h332 h329 h320 h319 h315 h314 h313 h309
  simp only [h356,h335,h334,h332,h329,h320,h319,h315,h314,h313,h309]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[5]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (5:ℕ) := by
  change v 345 = _
  have h345 := hg 345 (.add 312 331) (by decide +kernel)
  have h331 := hg 331 (.add 321 322) (by decide +kernel)
  have h322 := hg 322 (.add 312 321) (by decide +kernel)
  have h321 := hg 321 (.mul 15 107) (by decide +kernel)
  have h312 := hg 312 (.mul 14 16) (by decide +kernel)
  simp only [graphOpReal] at h345 h331 h322 h321 h312
  simp only [h345,h331,h322,h321,h312]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[6]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (6:ℕ) := by
  change v 359 = _
  have h359 := hg 359 (.add 340 355) (by decide +kernel)
  have h355 := hg 355 (.add 313 346) (by decide +kernel)
  have h346 := hg 346 (.add 323 341) (by decide +kernel)
  have h341 := hg 341 (.add 333 340) (by decide +kernel)
  have h340 := hg 340 (.mul 37 338) (by decide +kernel)
  have h338 := hg 338 (.mul 107 108) (by decide +kernel)
  have h333 := hg 333 (.add 324 332) (by decide +kernel)
  have h332 := hg 332 (.mul 107 107) (by decide +kernel)
  have h324 := hg 324 (.add 313 323) (by decide +kernel)
  have h323 := hg 323 (.mul 14 15) (by decide +kernel)
  have h313 := hg 313 (.mul 16 108) (by decide +kernel)
  simp only [graphOpReal] at h359 h355 h346 h341 h340 h338 h333 h332 h324 h323 h313
  simp only [h359,h355,h346,h341,h340,h338,h333,h332,h324,h323,h313]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[7]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (7:ℕ) := by
  change v 368 = _
  have h368 := hg 368 (.add 316 357) (by decide +kernel)
  have h357 := hg 357 (.add 325 347) (by decide +kernel)
  have h347 := hg 347 (.add 336 337) (by decide +kernel)
  have h337 := hg 337 (.add 326 336) (by decide +kernel)
  have h336 := hg 336 (.mul 14 107) (by decide +kernel)
  have h326 := hg 326 (.add 316 325) (by decide +kernel)
  have h325 := hg 325 (.mul 15 108) (by decide +kernel)
  have h316 := hg 316 (.mul 16 109) (by decide +kernel)
  simp only [graphOpReal] at h368 h357 h347 h337 h336 h326 h325 h316
  simp only [h368,h357,h347,h337,h336,h326,h325,h316]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[8]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (8:ℕ) := by
  change v 369 = _
  have h369 := hg 369 (.add 327 364) (by decide +kernel)
  have h364 := hg 364 (.add 358 363) (by decide +kernel)
  have h363 := hg 363 (.mul 37 361) (by decide +kernel)
  have h361 := hg 361 (.mul 108 108) (by decide +kernel)
  have h358 := hg 358 (.add 338 349) (by decide +kernel)
  have h349 := hg 349 (.add 339 348) (by decide +kernel)
  have h348 := hg 348 (.mul 14 14) (by decide +kernel)
  have h339 := hg 339 (.add 327 338) (by decide +kernel)
  have h338 := hg 338 (.mul 107 108) (by decide +kernel)
  have h327 := hg 327 (.mul 15 109) (by decide +kernel)
  simp only [graphOpReal] at h369 h364 h363 h361 h358 h349 h348 h339 h338 h327
  simp only [h369,h364,h363,h361,h358,h349,h348,h339,h338,h327]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[9]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (9:ℕ) := by
  change v 376 = _
  have h376 := hg 376 (.add 317 370) (by decide +kernel)
  have h370 := hg 370 (.add 342 360) (by decide +kernel)
  have h360 := hg 360 (.add 350 351) (by decide +kernel)
  have h351 := hg 351 (.add 343 350) (by decide +kernel)
  have h350 := hg 350 (.mul 14 108) (by decide +kernel)
  have h343 := hg 343 (.add 317 342) (by decide +kernel)
  have h342 := hg 342 (.mul 107 109) (by decide +kernel)
  have h317 := hg 317 (.mul 13 16) (by decide +kernel)
  simp only [graphOpReal] at h376 h370 h360 h351 h350 h343 h342 h317
  simp only [h376,h370,h360,h351,h350,h343,h342,h317]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[10]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (10:ℕ) := by
  change v 377 = _
  have h377 := hg 377 (.add 328 371) (by decide +kernel)
  have h371 := hg 371 (.add 352 362) (by decide +kernel)
  have h362 := hg 362 (.add 353 361) (by decide +kernel)
  have h361 := hg 361 (.mul 108 108) (by decide +kernel)
  have h353 := hg 353 (.add 328 352) (by decide +kernel)
  have h352 := hg 352 (.mul 14 109) (by decide +kernel)
  have h328 := hg 328 (.mul 13 15) (by decide +kernel)
  simp only [graphOpReal] at h377 h371 h362 h361 h353 h352 h328
  simp only [h377,h371,h362,h361,h353,h352,h328]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[11]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (11:ℕ) := by
  change v 378 = _
  have h378 := hg 378 (.add 344 372) (by decide +kernel)
  have h372 := hg 372 (.add 365 366) (by decide +kernel)
  have h366 := hg 366 (.add 344 365) (by decide +kernel)
  have h365 := hg 365 (.mul 108 109) (by decide +kernel)
  have h344 := hg 344 (.mul 13 107) (by decide +kernel)
  simp only [graphOpReal] at h378 h372 h366 h365 h344
  simp only [h378,h372,h366,h365,h344]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[12]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (12:ℕ) := by
  change v 379 = _
  have h379 := hg 379 (.add 354 374) (by decide +kernel)
  have h374 := hg 374 (.add 354 373) (by decide +kernel)
  have h373 := hg 373 (.mul 109 109) (by decide +kernel)
  have h354 := hg 354 (.mul 13 14) (by decide +kernel)
  simp only [graphOpReal] at h379 h374 h373 h354
  simp only [h379,h374,h373,h354]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[13]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (13:ℕ) := by
  change v 380 = _
  have h380 := hg 380 (.add 367 367) (by decide +kernel)
  have h367 := hg 367 (.mul 13 108) (by decide +kernel)
  simp only [graphOpReal] at h380 h367
  simp only [h380,h367]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[14]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (14:ℕ) := by
  change v 381 = _
  have h381 := hg 381 (.add 375 375) (by decide +kernel)
  have h375 := hg 375 (.mul 13 109) (by decide +kernel)
  simp only [graphOpReal] at h381 h375
  simp only [h381,h375]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[15]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (15:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitNN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeNNRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitNN[16]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) (16:ℕ) := by
  change v 382 = _
  have h382 := hg 382 (.mul 13 13) (by decide +kernel)
  simp only [graphOpReal] at h382
  simp only [h382]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeNNActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=17) sevenCubeLitNN v =
      (fun i : Fin 17 => convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitN v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeNNRow00 x v hg
  · exact sevenCubeNNRow01 x v hg
  · exact sevenCubeNNRow02 x v hg
  · exact sevenCubeNNRow03 x v hg
  · exact sevenCubeNNRow04 x v hg
  · exact sevenCubeNNRow05 x v hg
  · exact sevenCubeNNRow06 x v hg
  · exact sevenCubeNNRow07 x v hg
  · exact sevenCubeNNRow08 x v hg
  · exact sevenCubeNNRow09 x v hg
  · exact sevenCubeNNRow10 x v hg
  · exact sevenCubeNNRow11 x v hg
  · exact sevenCubeNNRow12 x v hg
  · exact sevenCubeNNRow13 x v hg
  · exact sevenCubeNNRow14 x v hg
  · exact sevenCubeNNRow15 x v hg
  · exact sevenCubeNNRow16 x v hg

#print axioms sevenCubeNNActualVec
end
end ChapterSixVolume
end
