import SevenNormThenRingPilot
import SevenOriginalResidual

-- SevenDirectConeMVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeMRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[0]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeMRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[1]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 13) := by
  change v 9 = _
  have h9 := hg 9 (.input 9) (by decide +kernel)
  simp only [graphOpReal] at h9
  simp only [h9]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[2]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 13) := by
  change v 8 = _
  have h8 := hg 8 (.input 8) (by decide +kernel)
  simp only [graphOpReal] at h8
  simp only [h8]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[3]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 13) := by
  change v 105 = _
  have h105 := hg 105 (.add 3 102) (by decide +kernel)
  have h102 := hg 102 (.mul 6 89) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h6 := hg 6 (.input 6) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h3 := hg 3 (.input 3) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h105 h102 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h6 h5 h4 h3 h0
  simp only [h105,h102,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h6,h5,h4,h3,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConeMRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[4]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 13) := by
  change v 7 = _
  have h7 := hg 7 (.input 7) (by decide +kernel)
  simp only [graphOpReal] at h7
  simp only [h7]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[5]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 13) := by
  change v 106 = _
  have h106 := hg 106 (.add 2 103) (by decide +kernel)
  have h103 := hg 103 (.mul 4 6) (by decide +kernel)
  have h6 := hg 6 (.input 6) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h106 h103 h6 h4 h2
  simp only [h106,h103,h6,h4,h2]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[6]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 13) := by
  change v 107 = _
  have h107 := hg 107 (.add 1 104) (by decide +kernel)
  have h104 := hg 104 (.mul 0 6) (by decide +kernel)
  have h6 := hg 6 (.input 6) (by decide +kernel)
  have h1 := hg 1 (.input 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h107 h104 h6 h1 h0
  simp only [h107,h104,h6,h1,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[7]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 13) := by
  change v 93 = _
  have h93 := hg 93 (.add 91 92) (by decide +kernel)
  have h92 := hg 92 (.mul 4 78) (by decide +kernel)
  have h91 := hg 91 (.add 89 90) (by decide +kernel)
  have h90 := hg 90 (.mul 0 84) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h93 h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h5 h4 h0
  simp only [h93,h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h5,h4,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[8]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 13) := by
  change v 6 = _
  have h6 := hg 6 (.input 6) (by decide +kernel)
  simp only [graphOpReal] at h6
  simp only [h6]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[9]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (9:Fin 13) := by
  change v 94 = _
  have h94 := hg 94 (.add 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h94 h84 h83 h82 h81 h80 h79 h4
  simp only [h94,h84,h83,h82,h81,h80,h79,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[10]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (10:Fin 13) := by
  change v 95 = _
  have h95 := hg 95 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h95 h78 h77 h76 h75 h0
  simp only [h95,h78,h77,h76,h75,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeMRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[11]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeMRow12 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitM[12]! v = sevenM (fun j : Fin 37 => x j.val) 1 (x 5) (12:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeMActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=13) sevenConeLitM v =
      (fun i : Fin 13 => sevenM (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeMRow00 x v hg
  · exact sevenConeMRow01 x v hg
  · exact sevenConeMRow02 x v hg
  · exact sevenConeMRow03 x v hg
  · exact sevenConeMRow04 x v hg
  · exact sevenConeMRow05 x v hg
  · exact sevenConeMRow06 x v hg
  · exact sevenConeMRow07 x v hg
  · exact sevenConeMRow08 x v hg
  · exact sevenConeMRow09 x v hg
  · exact sevenConeMRow10 x v hg
  · exact sevenConeMRow11 x v hg
  · exact sevenConeMRow12 x v hg

#print axioms sevenConeMActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeRVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeRRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[0]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeRRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[1]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 9) := by
  change v 12 = _
  have h12 := hg 12 (.input 12) (by decide +kernel)
  simp only [graphOpReal] at h12
  simp only [h12]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeRRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[2]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 9) := by
  change v 11 = _
  have h11 := hg 11 (.input 11) (by decide +kernel)
  simp only [graphOpReal] at h11
  simp only [h11]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeRRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[3]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 9) := by
  change v 89 = _
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h5 h4 h0
  simp only [h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h5,h4,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeRRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[4]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 9) := by
  change v 10 = _
  have h10 := hg 10 (.input 10) (by decide +kernel)
  simp only [graphOpReal] at h10
  simp only [h10]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeRRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[5]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 9) := by
  change v 4 = _
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h4
  simp only [h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeRRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[6]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 9) := by
  change v 0 = _
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h0
  simp only [h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeRRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[7]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeRRow08 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitR[8]! v = sevenR (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeRActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=9) sevenConeLitR v =
      (fun i : Fin 9 => sevenR (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeRRow00 x v hg
  · exact sevenConeRRow01 x v hg
  · exact sevenConeRRow02 x v hg
  · exact sevenConeRRow03 x v hg
  · exact sevenConeRRow04 x v hg
  · exact sevenConeRRow05 x v hg
  · exact sevenConeRRow06 x v hg
  · exact sevenConeRRow07 x v hg
  · exact sevenConeRRow08 x v hg

#print axioms sevenConeRActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeNVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeNRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[0]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeNRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[1]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 9) := by
  change v 16 = _
  have h16 := hg 16 (.input 16) (by decide +kernel)
  simp only [graphOpReal] at h16
  simp only [h16]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeNRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[2]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 9) := by
  change v 15 = _
  have h15 := hg 15 (.input 15) (by decide +kernel)
  simp only [graphOpReal] at h15
  simp only [h15]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeNRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[3]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 9) := by
  change v 108 = _
  have h108 := hg 108 (.mul 13 89) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h13 := hg 13 (.input 13) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h108 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h13 h5 h4 h0
  simp only [h108,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h13,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConeNRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[4]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 9) := by
  change v 14 = _
  have h14 := hg 14 (.input 14) (by decide +kernel)
  simp only [graphOpReal] at h14
  simp only [h14]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeNRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[5]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 9) := by
  change v 109 = _
  have h109 := hg 109 (.mul 4 13) (by decide +kernel)
  have h13 := hg 13 (.input 13) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h109 h13 h4
  simp only [h109,h13,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeNRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[6]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 9) := by
  change v 110 = _
  have h110 := hg 110 (.mul 0 13) (by decide +kernel)
  have h13 := hg 13 (.input 13) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h110 h13 h0
  simp only [h110,h13,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeNRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[7]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeNRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitN[8]! v = sevenN (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 9) := by
  change v 13 = _
  have h13 := hg 13 (.input 13) (by decide +kernel)
  simp only [graphOpReal] at h13
  simp only [h13]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeNActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=9) sevenConeLitN v =
      (fun i : Fin 9 => sevenN (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeNRow00 x v hg
  · exact sevenConeNRow01 x v hg
  · exact sevenConeNRow02 x v hg
  · exact sevenConeNRow03 x v hg
  · exact sevenConeNRow04 x v hg
  · exact sevenConeNRow05 x v hg
  · exact sevenConeNRow06 x v hg
  · exact sevenConeNRow07 x v hg
  · exact sevenConeNRow08 x v hg

#print axioms sevenConeNActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeKVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeKRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[0]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeKRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[1]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 9) := by
  change v 20 = _
  have h20 := hg 20 (.input 20) (by decide +kernel)
  simp only [graphOpReal] at h20
  simp only [h20]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeKRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[2]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 9) := by
  change v 19 = _
  have h19 := hg 19 (.input 19) (by decide +kernel)
  simp only [graphOpReal] at h19
  simp only [h19]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeKRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[3]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 9) := by
  change v 111 = _
  have h111 := hg 111 (.mul 17 89) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h17 := hg 17 (.input 17) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h111 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h17 h5 h4 h0
  simp only [h111,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h17,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConeKRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[4]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 9) := by
  change v 18 = _
  have h18 := hg 18 (.input 18) (by decide +kernel)
  simp only [graphOpReal] at h18
  simp only [h18]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeKRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[5]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 9) := by
  change v 112 = _
  have h112 := hg 112 (.mul 4 17) (by decide +kernel)
  have h17 := hg 17 (.input 17) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h112 h17 h4
  simp only [h112,h17,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeKRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[6]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 9) := by
  change v 113 = _
  have h113 := hg 113 (.mul 0 17) (by decide +kernel)
  have h17 := hg 17 (.input 17) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h113 h17 h0
  simp only [h113,h17,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeKRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[7]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeKRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitK[8]! v = sevenK (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 9) := by
  change v 17 = _
  have h17 := hg 17 (.input 17) (by decide +kernel)
  simp only [graphOpReal] at h17
  simp only [h17]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeKActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=9) sevenConeLitK v =
      (fun i : Fin 9 => sevenK (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeKRow00 x v hg
  · exact sevenConeKRow01 x v hg
  · exact sevenConeKRow02 x v hg
  · exact sevenConeKRow03 x v hg
  · exact sevenConeKRow04 x v hg
  · exact sevenConeKRow05 x v hg
  · exact sevenConeKRow06 x v hg
  · exact sevenConeKRow07 x v hg
  · exact sevenConeKRow08 x v hg

#print axioms sevenConeKActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeOVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeORow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[0]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 13) := by
  change v 28 = _
  have h28 := hg 28 (.input 28) (by decide +kernel)
  simp only [graphOpReal] at h28
  simp only [h28]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[1]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 13) := by
  change v 27 = _
  have h27 := hg 27 (.input 27) (by decide +kernel)
  simp only [graphOpReal] at h27
  simp only [h27]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[2]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 13) := by
  change v 26 = _
  have h26 := hg 26 (.input 26) (by decide +kernel)
  simp only [graphOpReal] at h26
  simp only [h26]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[3]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 13) := by
  change v 963 = _
  have h963 := hg 963 (.add 954 957) (by decide +kernel)
  have h957 := hg 957 (.mul 3 23) (by decide +kernel)
  have h954 := hg 954 (.mul 24 89) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h24 := hg 24 (.input 24) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h3 := hg 3 (.input 3) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h963 h957 h954 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h24 h23 h5 h4 h3 h0
  simp only [h963,h957,h954,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h24,h23,h5,h4,h3,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[4]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 13) := by
  change v 25 = _
  have h25 := hg 25 (.input 25) (by decide +kernel)
  simp only [graphOpReal] at h25
  simp only [h25]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[5]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 13) := by
  change v 964 = _
  have h964 := hg 964 (.add 955 958) (by decide +kernel)
  have h958 := hg 958 (.mul 2 23) (by decide +kernel)
  have h955 := hg 955 (.mul 4 24) (by decide +kernel)
  have h24 := hg 24 (.input 24) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h964 h958 h955 h24 h23 h4 h2
  simp only [h964,h958,h955,h24,h23,h4,h2]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[6]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 13) := by
  change v 965 = _
  have h965 := hg 965 (.add 956 959) (by decide +kernel)
  have h959 := hg 959 (.mul 1 23) (by decide +kernel)
  have h956 := hg 956 (.mul 0 24) (by decide +kernel)
  have h24 := hg 24 (.input 24) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h1 := hg 1 (.input 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h965 h959 h956 h24 h23 h1 h0
  simp only [h965,h959,h956,h24,h23,h1,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[7]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 13) := by
  change v 960 = _
  have h960 := hg 960 (.mul 23 93) (by decide +kernel)
  have h93 := hg 93 (.add 91 92) (by decide +kernel)
  have h92 := hg 92 (.mul 4 78) (by decide +kernel)
  have h91 := hg 91 (.add 89 90) (by decide +kernel)
  have h90 := hg 90 (.mul 0 84) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h960 h93 h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h23 h5 h4 h0
  simp only [h960,h93,h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h23,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConeORow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[8]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 13) := by
  change v 24 = _
  have h24 := hg 24 (.input 24) (by decide +kernel)
  simp only [graphOpReal] at h24
  simp only [h24]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeORow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[9]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (9:Fin 13) := by
  change v 961 = _
  have h961 := hg 961 (.mul 23 94) (by decide +kernel)
  have h94 := hg 94 (.add 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h961 h94 h84 h83 h82 h81 h80 h79 h23 h4
  simp only [h961,h94,h84,h83,h82,h81,h80,h79,h23,h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConeORow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[10]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (10:Fin 13) := by
  change v 962 = _
  have h962 := hg 962 (.mul 23 95) (by decide +kernel)
  have h95 := hg 95 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h23 := hg 23 (.input 23) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h962 h95 h78 h77 h76 h75 h23 h0
  simp only [h962,h95,h78,h77,h76,h75,h23,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConeORow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[11]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitO,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeORow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitO[12]! v = sevenO (fun j : Fin 37 => x j.val) 1 (x 5) (12:Fin 13) := by
  change v 23 = _
  have h23 := hg 23 (.input 23) (by decide +kernel)
  simp only [graphOpReal] at h23
  simp only [h23]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeOActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=13) sevenConeLitO v =
      (fun i : Fin 13 => sevenO (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeORow00 x v hg
  · exact sevenConeORow01 x v hg
  · exact sevenConeORow02 x v hg
  · exact sevenConeORow03 x v hg
  · exact sevenConeORow04 x v hg
  · exact sevenConeORow05 x v hg
  · exact sevenConeORow06 x v hg
  · exact sevenConeORow07 x v hg
  · exact sevenConeORow08 x v hg
  · exact sevenConeORow09 x v hg
  · exact sevenConeORow10 x v hg
  · exact sevenConeORow11 x v hg
  · exact sevenConeORow12 x v hg

#print axioms sevenConeOActualVec
end
end ChapterSixVolume
end

-- SevenDirectConePVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConePRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[0]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 13) := by
  change v 34 = _
  have h34 := hg 34 (.input 34) (by decide +kernel)
  simp only [graphOpReal] at h34
  simp only [h34]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[1]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 13) := by
  change v 33 = _
  have h33 := hg 33 (.input 33) (by decide +kernel)
  simp only [graphOpReal] at h33
  simp only [h33]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[2]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 13) := by
  change v 32 = _
  have h32 := hg 32 (.input 32) (by decide +kernel)
  simp only [graphOpReal] at h32
  simp only [h32]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[3]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 13) := by
  change v 1023 = _
  have h1023 := hg 1023 (.add 1014 1017) (by decide +kernel)
  have h1017 := hg 1017 (.mul 3 29) (by decide +kernel)
  have h1014 := hg 1014 (.mul 30 89) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h30 := hg 30 (.input 30) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h3 := hg 3 (.input 3) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h1023 h1017 h1014 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h30 h29 h5 h4 h3 h0
  simp only [h1023,h1017,h1014,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h30,h29,h5,h4,h3,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[4]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 13) := by
  change v 31 = _
  have h31 := hg 31 (.input 31) (by decide +kernel)
  simp only [graphOpReal] at h31
  simp only [h31]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[5]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 13) := by
  change v 1024 = _
  have h1024 := hg 1024 (.add 1015 1018) (by decide +kernel)
  have h1018 := hg 1018 (.mul 2 29) (by decide +kernel)
  have h1015 := hg 1015 (.mul 4 30) (by decide +kernel)
  have h30 := hg 30 (.input 30) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h1024 h1018 h1015 h30 h29 h4 h2
  simp only [h1024,h1018,h1015,h30,h29,h4,h2]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[6]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 13) := by
  change v 1025 = _
  have h1025 := hg 1025 (.add 1016 1019) (by decide +kernel)
  have h1019 := hg 1019 (.mul 1 29) (by decide +kernel)
  have h1016 := hg 1016 (.mul 0 30) (by decide +kernel)
  have h30 := hg 30 (.input 30) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h1 := hg 1 (.input 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h1025 h1019 h1016 h30 h29 h1 h0
  simp only [h1025,h1019,h1016,h30,h29,h1,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[7]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 13) := by
  change v 1020 = _
  have h1020 := hg 1020 (.mul 29 93) (by decide +kernel)
  have h93 := hg 93 (.add 91 92) (by decide +kernel)
  have h92 := hg 92 (.mul 4 78) (by decide +kernel)
  have h91 := hg 91 (.add 89 90) (by decide +kernel)
  have h90 := hg 90 (.mul 0 84) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h1020 h93 h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h29 h5 h4 h0
  simp only [h1020,h93,h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h29,h5,h4,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConePRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[8]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 13) := by
  change v 30 = _
  have h30 := hg 30 (.input 30) (by decide +kernel)
  simp only [graphOpReal] at h30
  simp only [h30]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[9]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (9:Fin 13) := by
  change v 1021 = _
  have h1021 := hg 1021 (.mul 29 94) (by decide +kernel)
  have h94 := hg 94 (.add 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h1021 h94 h84 h83 h82 h81 h80 h79 h29 h4
  simp only [h1021,h94,h84,h83,h82,h81,h80,h79,h29,h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConePRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[10]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (10:Fin 13) := by
  change v 1022 = _
  have h1022 := hg 1022 (.mul 29 95) (by decide +kernel)
  have h95 := hg 95 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h29 := hg 29 (.input 29) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h1022 h95 h78 h77 h76 h75 h29 h0
  simp only [h1022,h95,h78,h77,h76,h75,h29,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenConePRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[11]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitP,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConePRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitP[12]! v = sevenP (fun j : Fin 37 => x j.val) 1 (x 5) (12:Fin 13) := by
  change v 29 = _
  have h29 := hg 29 (.input 29) (by decide +kernel)
  simp only [graphOpReal] at h29
  simp only [h29]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConePActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=13) sevenConeLitP v =
      (fun i : Fin 13 => sevenP (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConePRow00 x v hg
  · exact sevenConePRow01 x v hg
  · exact sevenConePRow02 x v hg
  · exact sevenConePRow03 x v hg
  · exact sevenConePRow04 x v hg
  · exact sevenConePRow05 x v hg
  · exact sevenConePRow06 x v hg
  · exact sevenConePRow07 x v hg
  · exact sevenConePRow08 x v hg
  · exact sevenConePRow09 x v hg
  · exact sevenConePRow10 x v hg
  · exact sevenConePRow11 x v hg
  · exact sevenConePRow12 x v hg

#print axioms sevenConePActualVec
end
end ChapterSixVolume
end
