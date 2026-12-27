import SevenDirectStageHelpers
import SevenOriginalResidual
import SevenNormThenRingPilot

-- SevenDirectConeHPart00.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeHRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[0]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeHRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[1]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeHRow02 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[2]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeHRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[3]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 9) := by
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
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem sevenConeHRow04 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[4]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeHRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[5]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 9) := by
  change v 4 = _
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h4
  simp only [h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeHRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[6]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 9) := by
  change v 0 = _
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h0
  simp only [h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeHRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[7]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

end
end ChapterSixVolume
end

-- SevenDirectConeHPart01.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeHRow08 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitH[8]! v = sevenH (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

end
end ChapterSixVolume
end

-- SevenDirectConeMMVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeMMRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[0]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (0:ℕ) := by
  change v 116 = _
  have h116 := hg 116 (.mul 74 114) (by decide +kernel)
  have h114 := hg 114 (.mul 9 9) (by decide +kernel)
  simp only [graphOpReal] at h116 h114
  simp only [h116,h114]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[1]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitMM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeMMRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[2]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (2:ℕ) := by
  change v 157 = _
  have h157 := hg 157 (.add 120 121) (by decide +kernel)
  have h121 := hg 121 (.add 115 120) (by decide +kernel)
  have h120 := hg 120 (.mul 74 118) (by decide +kernel)
  have h118 := hg 118 (.mul 9 105) (by decide +kernel)
  have h115 := hg 115 (.mul 73 114) (by decide +kernel)
  have h114 := hg 114 (.mul 9 9) (by decide +kernel)
  simp only [graphOpReal] at h157 h121 h120 h118 h115 h114
  simp only [h157,h121,h120,h118,h115,h114]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[3]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (3:ℕ) := by
  change v 138 = _
  have h138 := hg 138 (.add 117 117) (by decide +kernel)
  have h117 := hg 117 (.mul 8 9) (by decide +kernel)
  simp only [graphOpReal] at h138 h117
  simp only [h138,h117]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[4]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (4:ℕ) := by
  change v 205 = _
  have h205 := hg 205 (.add 125 163) (by decide +kernel)
  have h163 := hg 163 (.add 156 162) (by decide +kernel)
  have h162 := hg 162 (.mul 74 159) (by decide +kernel)
  have h159 := hg 159 (.mul 105 105) (by decide +kernel)
  have h156 := hg 156 (.add 119 140) (by decide +kernel)
  have h140 := hg 140 (.add 126 139) (by decide +kernel)
  have h139 := hg 139 (.mul 8 8) (by decide +kernel)
  have h126 := hg 126 (.add 119 125) (by decide +kernel)
  have h125 := hg 125 (.mul 74 123) (by decide +kernel)
  have h123 := hg 123 (.mul 9 106) (by decide +kernel)
  have h119 := hg 119 (.mul 73 118) (by decide +kernel)
  have h118 := hg 118 (.mul 9 105) (by decide +kernel)
  simp only [graphOpReal] at h205 h163 h162 h159 h156 h140 h139 h126 h125 h123 h119 h118
  simp only [h205,h163,h162,h159,h156,h140,h139,h126,h125,h123,h119,h118]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[5]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (5:ℕ) := by
  change v 187 = _
  have h187 := hg 187 (.add 122 158) (by decide +kernel)
  have h158 := hg 158 (.add 141 142) (by decide +kernel)
  have h142 := hg 142 (.add 122 141) (by decide +kernel)
  have h141 := hg 141 (.mul 8 105) (by decide +kernel)
  have h122 := hg 122 (.mul 7 9) (by decide +kernel)
  simp only [graphOpReal] at h187 h158 h142 h141 h122
  simp only [h187,h158,h142,h141,h122]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[6]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (6:ℕ) := by
  change v 247 = _
  have h247 := hg 247 (.add 130 208) (by decide +kernel)
  have h208 := hg 208 (.add 169 204) (by decide +kernel)
  have h204 := hg 204 (.add 124 188) (by decide +kernel)
  have h188 := hg 188 (.add 143 170) (by decide +kernel)
  have h170 := hg 170 (.add 161 169) (by decide +kernel)
  have h169 := hg 169 (.mul 74 166) (by decide +kernel)
  have h166 := hg 166 (.mul 105 106) (by decide +kernel)
  have h161 := hg 161 (.add 144 160) (by decide +kernel)
  have h160 := hg 160 (.mul 73 159) (by decide +kernel)
  have h159 := hg 159 (.mul 105 105) (by decide +kernel)
  have h144 := hg 144 (.add 131 143) (by decide +kernel)
  have h143 := hg 143 (.mul 7 8) (by decide +kernel)
  have h131 := hg 131 (.add 124 130) (by decide +kernel)
  have h130 := hg 130 (.mul 74 128) (by decide +kernel)
  have h128 := hg 128 (.mul 9 93) (by decide +kernel)
  have h124 := hg 124 (.mul 73 123) (by decide +kernel)
  have h123 := hg 123 (.mul 9 106) (by decide +kernel)
  simp only [graphOpReal] at h247 h208 h204 h188 h170 h169 h166 h161 h160 h159 h144 h143 h131 h130 h128 h124 h123
  simp only [h247,h208,h204,h188,h170,h169,h166,h161,h160,h159,h144,h143,h131,h130,h128,h124,h123]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[7]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (7:ℕ) := by
  change v 231 = _
  have h231 := hg 231 (.add 127 206) (by decide +kernel)
  have h206 := hg 206 (.add 145 189) (by decide +kernel)
  have h189 := hg 189 (.add 164 165) (by decide +kernel)
  have h165 := hg 165 (.add 146 164) (by decide +kernel)
  have h164 := hg 164 (.mul 7 105) (by decide +kernel)
  have h146 := hg 146 (.add 127 145) (by decide +kernel)
  have h145 := hg 145 (.mul 8 106) (by decide +kernel)
  have h127 := hg 127 (.mul 9 107) (by decide +kernel)
  simp only [graphOpReal] at h231 h206 h189 h165 h164 h146 h145 h127
  simp only [h231,h206,h189,h165,h164,h146,h145,h127]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[9]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (9:ℕ) := by
  change v 269 = _
  have h269 := hg 269 (.add 132 248) (by decide +kernel)
  have h248 := hg 248 (.add 149 233) (by decide +kernel)
  have h233 := hg 233 (.add 171 209) (by decide +kernel)
  have h209 := hg 209 (.add 192 193) (by decide +kernel)
  have h193 := hg 193 (.add 172 192) (by decide +kernel)
  have h192 := hg 192 (.mul 7 106) (by decide +kernel)
  have h172 := hg 172 (.add 150 171) (by decide +kernel)
  have h171 := hg 171 (.mul 105 107) (by decide +kernel)
  have h150 := hg 150 (.add 132 149) (by decide +kernel)
  have h149 := hg 149 (.mul 8 93) (by decide +kernel)
  have h132 := hg 132 (.mul 6 9) (by decide +kernel)
  simp only [graphOpReal] at h269 h248 h233 h209 h193 h192 h172 h171 h150 h149 h132
  simp only [h269,h248,h233,h209,h193,h192,h172,h171,h150,h149,h132]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[10]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (10:ℕ) := by
  change v 286 = _
  have h286 := hg 286 (.add 183 282) (by decide +kernel)
  have h282 := hg 282 (.add 134 270) (by decide +kernel)
  have h270 := hg 270 (.add 151 253) (by decide +kernel)
  have h253 := hg 253 (.add 220 249) (by decide +kernel)
  have h249 := hg 249 (.add 174 234) (by decide +kernel)
  have h234 := hg 234 (.add 194 221) (by decide +kernel)
  have h221 := hg 221 (.add 212 220) (by decide +kernel)
  have h220 := hg 220 (.mul 74 217) (by decide +kernel)
  have h217 := hg 217 (.mul 93 106) (by decide +kernel)
  have h212 := hg 212 (.add 195 211) (by decide +kernel)
  have h211 := hg 211 (.mul 73 210) (by decide +kernel)
  have h210 := hg 210 (.mul 106 106) (by decide +kernel)
  have h195 := hg 195 (.add 184 194) (by decide +kernel)
  have h194 := hg 194 (.mul 7 107) (by decide +kernel)
  have h184 := hg 184 (.add 175 183) (by decide +kernel)
  have h183 := hg 183 (.mul 74 180) (by decide +kernel)
  have h180 := hg 180 (.mul 94 105) (by decide +kernel)
  have h175 := hg 175 (.add 152 174) (by decide +kernel)
  have h174 := hg 174 (.mul 73 173) (by decide +kernel)
  have h173 := hg 173 (.mul 93 105) (by decide +kernel)
  have h152 := hg 152 (.add 134 151) (by decide +kernel)
  have h151 := hg 151 (.mul 6 8) (by decide +kernel)
  have h134 := hg 134 (.mul 73 133) (by decide +kernel)
  have h133 := hg 133 (.mul 9 94) (by decide +kernel)
  simp only [graphOpReal] at h286 h282 h270 h253 h249 h234 h221 h220 h217 h212 h211 h210 h195 h194 h184 h183 h180 h175 h174 h173 h152 h151 h134 h133
  simp only [h286,h282,h270,h253,h249,h234,h221,h220,h217,h212,h211,h210,h195,h194,h184,h183,h180,h175,h174,h173,h152,h151,h134,h133]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[11]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (11:ℕ) := by
  change v 301 = _
  have h301 := hg 301 (.add 137 284) (by decide +kernel)
  have h284 := hg 284 (.add 153 271) (by decide +kernel)
  have h271 := hg 271 (.add 178 251) (by decide +kernel)
  have h251 := hg 251 (.add 196 235) (by decide +kernel)
  have h235 := hg 235 (.add 215 216) (by decide +kernel)
  have h216 := hg 216 (.add 197 215) (by decide +kernel)
  have h215 := hg 215 (.mul 106 107) (by decide +kernel)
  have h197 := hg 197 (.add 179 196) (by decide +kernel)
  have h196 := hg 196 (.mul 7 93) (by decide +kernel)
  have h179 := hg 179 (.add 154 178) (by decide +kernel)
  have h178 := hg 178 (.mul 6 105) (by decide +kernel)
  have h154 := hg 154 (.add 137 153) (by decide +kernel)
  have h153 := hg 153 (.mul 8 94) (by decide +kernel)
  have h137 := hg 137 (.mul 9 95) (by decide +kernel)
  simp only [graphOpReal] at h301 h284 h271 h251 h235 h216 h215 h197 h196 h179 h178 h154 h153 h137
  simp only [h301,h284,h271,h251,h235,h216,h215,h197,h196,h179,h178,h154,h153,h137]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[12]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (12:ℕ) := by
  change v 302 = _
  have h302 := hg 302 (.add 155 289) (by decide +kernel)
  have h289 := hg 289 (.add 227 285) (by decide +kernel)
  have h285 := hg 285 (.add 181 272) (by decide +kernel)
  have h272 := hg 272 (.add 198 259) (by decide +kernel)
  have h259 := hg 259 (.add 252 258) (by decide +kernel)
  have h258 := hg 258 (.mul 74 255) (by decide +kernel)
  have h255 := hg 255 (.mul 93 93) (by decide +kernel)
  have h252 := hg 252 (.add 218 237) (by decide +kernel)
  have h237 := hg 237 (.add 228 236) (by decide +kernel)
  have h236 := hg 236 (.mul 107 107) (by decide +kernel)
  have h228 := hg 228 (.add 219 227) (by decide +kernel)
  have h227 := hg 227 (.mul 74 224) (by decide +kernel)
  have h224 := hg 224 (.mul 94 106) (by decide +kernel)
  have h219 := hg 219 (.add 199 218) (by decide +kernel)
  have h218 := hg 218 (.mul 73 217) (by decide +kernel)
  have h217 := hg 217 (.mul 93 106) (by decide +kernel)
  have h199 := hg 199 (.add 182 198) (by decide +kernel)
  have h198 := hg 198 (.mul 6 7) (by decide +kernel)
  have h182 := hg 182 (.add 155 181) (by decide +kernel)
  have h181 := hg 181 (.mul 73 180) (by decide +kernel)
  have h180 := hg 180 (.mul 94 105) (by decide +kernel)
  have h155 := hg 155 (.mul 8 95) (by decide +kernel)
  simp only [graphOpReal] at h302 h289 h285 h272 h259 h258 h255 h252 h237 h236 h228 h227 h224 h219 h218 h217 h199 h198 h182 h181 h180 h155
  simp only [h302,h289,h285,h272,h259,h258,h255,h252,h237,h236,h228,h227,h224,h219,h218,h217,h199,h198,h182,h181,h180,h155]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[13]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (13:ℕ) := by
  change v 312 = _
  have h312 := hg 312 (.add 9 303) (by decide +kernel)
  have h303 := hg 303 (.add 185 287) (by decide +kernel)
  have h287 := hg 287 (.add 200 273) (by decide +kernel)
  have h273 := hg 273 (.add 222 254) (by decide +kernel)
  have h254 := hg 254 (.add 238 239) (by decide +kernel)
  have h239 := hg 239 (.add 223 238) (by decide +kernel)
  have h238 := hg 238 (.mul 93 107) (by decide +kernel)
  have h223 := hg 223 (.add 201 222) (by decide +kernel)
  have h222 := hg 222 (.mul 6 106) (by decide +kernel)
  have h201 := hg 201 (.add 186 200) (by decide +kernel)
  have h200 := hg 200 (.mul 7 94) (by decide +kernel)
  have h186 := hg 186 (.add 9 185) (by decide +kernel)
  have h185 := hg 185 (.mul 95 105) (by decide +kernel)
  simp only [graphOpReal] at h312 h303 h287 h273 h254 h239 h238 h223 h222 h201 h200 h186 h185
  simp only [h312,h303,h287,h273,h254,h239,h238,h223,h222,h201,h200,h186,h185]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[14]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (14:ℕ) := by
  change v 313 = _
  have h313 := hg 313 (.add 8 304) (by decide +kernel)
  have h304 := hg 304 (.add 202 292) (by decide +kernel)
  have h292 := hg 292 (.add 265 288) (by decide +kernel)
  have h288 := hg 288 (.add 225 274) (by decide +kernel)
  have h274 := hg 274 (.add 240 266) (by decide +kernel)
  have h266 := hg 266 (.add 257 265) (by decide +kernel)
  have h265 := hg 265 (.mul 74 262) (by decide +kernel)
  have h262 := hg 262 (.mul 93 94) (by decide +kernel)
  have h257 := hg 257 (.add 241 256) (by decide +kernel)
  have h256 := hg 256 (.mul 73 255) (by decide +kernel)
  have h255 := hg 255 (.mul 93 93) (by decide +kernel)
  have h241 := hg 241 (.add 226 240) (by decide +kernel)
  have h240 := hg 240 (.mul 6 107) (by decide +kernel)
  have h226 := hg 226 (.add 203 225) (by decide +kernel)
  have h225 := hg 225 (.mul 73 224) (by decide +kernel)
  have h224 := hg 224 (.mul 94 106) (by decide +kernel)
  have h203 := hg 203 (.add 8 202) (by decide +kernel)
  have h202 := hg 202 (.mul 7 95) (by decide +kernel)
  simp only [graphOpReal] at h313 h304 h292 h288 h274 h266 h265 h262 h257 h256 h255 h241 h240 h226 h225 h224 h203 h202
  simp only [h313,h304,h292,h288,h274,h266,h265,h262,h257,h256,h255,h241,h240,h226,h225,h224,h203,h202]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[15]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (15:ℕ) := by
  change v 314 = _
  have h314 := hg 314 (.add 105 305) (by decide +kernel)
  have h305 := hg 305 (.add 229 290) (by decide +kernel)
  have h290 := hg 290 (.add 242 275) (by decide +kernel)
  have h275 := hg 275 (.add 260 261) (by decide +kernel)
  have h261 := hg 261 (.add 243 260) (by decide +kernel)
  have h260 := hg 260 (.mul 6 93) (by decide +kernel)
  have h243 := hg 243 (.add 230 242) (by decide +kernel)
  have h242 := hg 242 (.mul 94 107) (by decide +kernel)
  have h230 := hg 230 (.add 105 229) (by decide +kernel)
  have h229 := hg 229 (.mul 95 106) (by decide +kernel)
  simp only [graphOpReal] at h314 h305 h290 h275 h261 h260 h243 h242 h230 h229
  simp only [h314,h305,h290,h275,h261,h260,h243,h242,h230,h229]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[16]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (16:ℕ) := by
  change v 315 = _
  have h315 := hg 315 (.add 7 306) (by decide +kernel)
  have h306 := hg 306 (.add 244 298) (by decide +kernel)
  have h298 := hg 298 (.add 291 297) (by decide +kernel)
  have h297 := hg 297 (.mul 74 294) (by decide +kernel)
  have h294 := hg 294 (.mul 94 94) (by decide +kernel)
  have h291 := hg 291 (.add 263 277) (by decide +kernel)
  have h277 := hg 277 (.add 264 276) (by decide +kernel)
  have h276 := hg 276 (.mul 6 6) (by decide +kernel)
  have h264 := hg 264 (.add 245 263) (by decide +kernel)
  have h263 := hg 263 (.mul 73 262) (by decide +kernel)
  have h262 := hg 262 (.mul 93 94) (by decide +kernel)
  have h245 := hg 245 (.add 7 244) (by decide +kernel)
  have h244 := hg 244 (.mul 95 107) (by decide +kernel)
  simp only [graphOpReal] at h315 h306 h298 h297 h294 h291 h277 h276 h264 h263 h262 h245 h244
  simp only [h315,h306,h298,h297,h294,h291,h277,h276,h264,h263,h262,h245,h244]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[17]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (17:ℕ) := by
  change v 316 = _
  have h316 := hg 316 (.add 106 307) (by decide +kernel)
  have h307 := hg 307 (.add 267 293) (by decide +kernel)
  have h293 := hg 293 (.add 278 279) (by decide +kernel)
  have h279 := hg 279 (.add 268 278) (by decide +kernel)
  have h278 := hg 278 (.mul 6 94) (by decide +kernel)
  have h268 := hg 268 (.add 106 267) (by decide +kernel)
  have h267 := hg 267 (.mul 93 95) (by decide +kernel)
  simp only [graphOpReal] at h316 h307 h293 h279 h278 h268 h267
  simp only [h316,h307,h293,h279,h278,h268,h267]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[18]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (18:ℕ) := by
  change v 317 = _
  have h317 := hg 317 (.add 107 308) (by decide +kernel)
  have h308 := hg 308 (.add 280 296) (by decide +kernel)
  have h296 := hg 296 (.add 281 295) (by decide +kernel)
  have h295 := hg 295 (.mul 73 294) (by decide +kernel)
  have h294 := hg 294 (.mul 94 94) (by decide +kernel)
  have h281 := hg 281 (.add 107 280) (by decide +kernel)
  have h280 := hg 280 (.mul 6 95) (by decide +kernel)
  simp only [graphOpReal] at h317 h308 h296 h295 h294 h281 h280
  simp only [h317,h308,h296,h295,h294,h281,h280]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow19 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[19]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (19:ℕ) := by
  change v 318 = _
  have h318 := hg 318 (.add 93 309) (by decide +kernel)
  have h309 := hg 309 (.add 299 300) (by decide +kernel)
  have h300 := hg 300 (.add 93 299) (by decide +kernel)
  have h299 := hg 299 (.mul 94 95) (by decide +kernel)
  simp only [graphOpReal] at h318 h309 h300 h299
  simp only [h318,h309,h300,h299]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[20]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (20:ℕ) := by
  change v 319 = _
  have h319 := hg 319 (.add 6 311) (by decide +kernel)
  have h311 := hg 311 (.add 6 310) (by decide +kernel)
  have h310 := hg 310 (.mul 95 95) (by decide +kernel)
  simp only [graphOpReal] at h319 h311 h310
  simp only [h319,h311,h310]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring

theorem sevenConeMMRow21 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[21]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (21:ℕ) := by
  change v 320 = _
  have h320 := hg 320 (.add 94 94) (by decide +kernel)
  simp only [graphOpReal] at h320
  simp only [h320]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeMMRow22 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[22]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (22:ℕ) := by
  change v 321 = _
  have h321 := hg 321 (.add 95 95) (by decide +kernel)
  simp only [graphOpReal] at h321
  simp only [h321]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeMMRow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[23]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (23:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitMM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeMMRow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[24]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) (24:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitMM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeMMActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=25) sevenConeLitMM v =
      (fun i : Fin 25 => convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=13) sevenConeLitM v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeMMRow00 x v hg
  · exact sevenConeMMRow01 x v hg
  · exact sevenConeMMRow02 x v hg
  · exact sevenConeMMRow03 x v hg
  · exact sevenConeMMRow04 x v hg
  · exact sevenConeMMRow05 x v hg
  · exact sevenConeMMRow06 x v hg
  · exact sevenConeMMRow07 x v hg
  · exact sevenConeMM8Actual x v hg
  · exact sevenConeMMRow09 x v hg
  · exact sevenConeMMRow10 x v hg
  · exact sevenConeMMRow11 x v hg
  · exact sevenConeMMRow12 x v hg
  · exact sevenConeMMRow13 x v hg
  · exact sevenConeMMRow14 x v hg
  · exact sevenConeMMRow15 x v hg
  · exact sevenConeMMRow16 x v hg
  · exact sevenConeMMRow17 x v hg
  · exact sevenConeMMRow18 x v hg
  · exact sevenConeMMRow19 x v hg
  · exact sevenConeMMRow20 x v hg
  · exact sevenConeMMRow21 x v hg
  · exact sevenConeMMRow22 x v hg
  · exact sevenConeMMRow23 x v hg
  · exact sevenConeMMRow24 x v hg

#print axioms sevenConeMMActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeFGPilot20.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeFGRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[20]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (20:ℕ) := by
  change v 2091 = _
  have h2091 := hg 2091 (.add 2048 2090) (by decide +kernel)
  have h2090 := hg 2090 (.mul 74 2087) (by decide +kernel)
  have h2087 := hg 2087 (.mul 33 320) (by decide +kernel)
  have h2048 := hg 2048 (.add 1995 2047) (by decide +kernel)
  have h2047 := hg 2047 (.mul 1002 1026) (by decide +kernel)
  have h1995 := hg 1995 (.add 1986 1994) (by decide +kernel)
  have h1994 := hg 1994 (.mul 74 1991) (by decide +kernel)
  have h1991 := hg 1991 (.mul 318 1028) (by decide +kernel)
  have h1986 := hg 1986 (.add 1949 1985) (by decide +kernel)
  have h1985 := hg 1985 (.mul 73 1984) (by decide +kernel)
  have h1984 := hg 1984 (.mul 33 318) (by decide +kernel)
  have h1949 := hg 1949 (.add 1899 1948) (by decide +kernel)
  have h1948 := hg 1948 (.mul 1001 1027) (by decide +kernel)
  have h1899 := hg 1899 (.add 1890 1898) (by decide +kernel)
  have h1898 := hg 1898 (.mul 74 1895) (by decide +kernel)
  have h1895 := hg 1895 (.mul 999 1030) (by decide +kernel)
  have h1890 := hg 1890 (.add 1850 1889) (by decide +kernel)
  have h1889 := hg 1889 (.mul 73 1888) (by decide +kernel)
  have h1888 := hg 1888 (.mul 999 1028) (by decide +kernel)
  have h1850 := hg 1850 (.add 1803 1849) (by decide +kernel)
  have h1849 := hg 1849 (.mul 997 1029) (by decide +kernel)
  have h1803 := hg 1803 (.add 1794 1802) (by decide +kernel)
  have h1802 := hg 1802 (.mul 74 1799) (by decide +kernel)
  have h1799 := hg 1799 (.mul 995 1032) (by decide +kernel)
  have h1794 := hg 1794 (.add 1751 1793) (by decide +kernel)
  have h1793 := hg 1793 (.mul 73 1792) (by decide +kernel)
  have h1792 := hg 1792 (.mul 995 1030) (by decide +kernel)
  have h1751 := hg 1751 (.add 1707 1750) (by decide +kernel)
  have h1750 := hg 1750 (.mul 993 1031) (by decide +kernel)
  have h1707 := hg 1707 (.add 1698 1706) (by decide +kernel)
  have h1706 := hg 1706 (.mul 74 1703) (by decide +kernel)
  have h1703 := hg 1703 (.mul 991 1034) (by decide +kernel)
  have h1698 := hg 1698 (.add 1652 1697) (by decide +kernel)
  have h1697 := hg 1697 (.mul 73 1696) (by decide +kernel)
  have h1696 := hg 1696 (.mul 991 1032) (by decide +kernel)
  have h1652 := hg 1652 (.add 1611 1651) (by decide +kernel)
  have h1651 := hg 1651 (.mul 1013 1033) (by decide +kernel)
  have h1611 := hg 1611 (.add 1602 1610) (by decide +kernel)
  have h1610 := hg 1610 (.mul 74 1607) (by decide +kernel)
  have h1607 := hg 1607 (.mul 945 987) (by decide +kernel)
  have h1602 := hg 1602 (.add 1553 1601) (by decide +kernel)
  have h1601 := hg 1601 (.mul 73 1600) (by decide +kernel)
  have h1600 := hg 1600 (.mul 987 1034) (by decide +kernel)
  have h1553 := hg 1553 (.add 1515 1552) (by decide +kernel)
  have h1552 := hg 1552 (.mul 1012 1035) (by decide +kernel)
  have h1515 := hg 1515 (.add 1506 1514) (by decide +kernel)
  have h1514 := hg 1514 (.mul 74 1511) (by decide +kernel)
  have h1511 := hg 1511 (.mul 949 1011) (by decide +kernel)
  have h1506 := hg 1506 (.add 1454 1505) (by decide +kernel)
  have h1505 := hg 1505 (.mul 73 1504) (by decide +kernel)
  have h1504 := hg 1504 (.mul 945 1011) (by decide +kernel)
  have h1454 := hg 1454 (.add 1419 1453) (by decide +kernel)
  have h1453 := hg 1453 (.mul 1010 1036) (by decide +kernel)
  have h1419 := hg 1419 (.add 1410 1418) (by decide +kernel)
  have h1418 := hg 1418 (.mul 74 1415) (by decide +kernel)
  have h1415 := hg 1415 (.mul 810 1009) (by decide +kernel)
  have h1410 := hg 1410 (.add 1355 1409) (by decide +kernel)
  have h1409 := hg 1409 (.mul 73 1408) (by decide +kernel)
  have h1408 := hg 1408 (.mul 949 1009) (by decide +kernel)
  have h1355 := hg 1355 (.add 1323 1354) (by decide +kernel)
  have h1354 := hg 1354 (.mul 951 1008) (by decide +kernel)
  have h1323 := hg 1323 (.add 1314 1322) (by decide +kernel)
  have h1322 := hg 1322 (.mul 74 1319) (by decide +kernel)
  have h1319 := hg 1319 (.mul 812 1007) (by decide +kernel)
  have h1314 := hg 1314 (.add 1256 1313) (by decide +kernel)
  have h1313 := hg 1313 (.mul 73 1312) (by decide +kernel)
  have h1312 := hg 1312 (.mul 810 1007) (by decide +kernel)
  have h1256 := hg 1256 (.add 1218 1255) (by decide +kernel)
  have h1255 := hg 1255 (.mul 953 1006) (by decide +kernel)
  have h1218 := hg 1218 (.add 1157 1217) (by decide +kernel)
  have h1217 := hg 1217 (.mul 73 1216) (by decide +kernel)
  have h1216 := hg 1216 (.mul 812 1005) (by decide +kernel)
  have h1157 := hg 1157 (.add 1003 1156) (by decide +kernel)
  have h1156 := hg 1156 (.mul 813 1004) (by decide +kernel)
  simp only [graphOpReal] at h2091 h2090 h2087 h2048 h2047 h1995 h1994 h1991 h1986 h1985 h1984 h1949 h1948 h1899 h1898 h1895 h1890 h1889 h1888 h1850 h1849 h1803 h1802 h1799 h1794 h1793 h1792 h1751 h1750 h1707 h1706 h1703 h1698 h1697 h1696 h1652 h1651 h1611 h1610 h1607 h1602 h1601 h1600 h1553 h1552 h1515 h1514 h1511 h1506 h1505 h1504 h1454 h1453 h1419 h1418 h1415 h1410 h1409 h1408 h1355 h1354 h1323 h1322 h1319 h1314 h1313 h1312 h1256 h1255 h1218 h1217 h1216 h1157 h1156
  simp only [h2091,h2090,h2087,h2048,h2047,h1995,h1994,h1991,h1986,h1985,h1984,h1949,h1948,h1899,h1898,h1895,h1890,h1889,h1888,h1850,h1849,h1803,h1802,h1799,h1794,h1793,h1792,h1751,h1750,h1707,h1706,h1703,h1698,h1697,h1696,h1652,h1651,h1611,h1610,h1607,h1602,h1601,h1600,h1553,h1552,h1515,h1514,h1511,h1506,h1505,h1504,h1454,h1453,h1419,h1418,h1415,h1410,h1409,h1408,h1355,h1354,h1323,h1322,h1319,h1314,h1313,h1312,h1256,h1255,h1218,h1217,h1216,h1157,h1156]
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]; ring


#print axioms sevenConeFGRow20
end
end ChapterSixVolume
end

-- SevenDirectConeHVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeHActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=9) sevenConeLitH v =
      (fun i : Fin 9 => sevenH (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeHRow00 x v hg
  · exact sevenConeHRow01 x v hg
  · exact sevenConeHRow02 x v hg
  · exact sevenConeHRow03 x v hg
  · exact sevenConeHRow04 x v hg
  · exact sevenConeHRow05 x v hg
  · exact sevenConeHRow06 x v hg
  · exact sevenConeHRow07 x v hg
  · exact sevenConeHRow08 x v hg

#print axioms sevenConeHActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeTVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeTRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[0]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (0:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[1]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (1:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTRow02 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[2]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (2:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[3]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (3:Fin 13) := by
  change v 3 = _
  have h3 := hg 3 (.input 3) (by decide +kernel)
  simp only [graphOpReal] at h3
  simp only [h3]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeTRow04 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[4]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (4:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[5]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (5:Fin 13) := by
  change v 2 = _
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h2
  simp only [h2]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeTRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[6]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (6:Fin 13) := by
  change v 1 = _
  have h1 := hg 1 (.input 1) (by decide +kernel)
  simp only [graphOpReal] at h1
  simp only [h1]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeTRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[7]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (7:Fin 13) := by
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
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeTRow08 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[8]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (8:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[9]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (9:Fin 13) := by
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
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeTRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[10]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (10:Fin 13) := by
  change v 95 = _
  have h95 := hg 95 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h95 h78 h77 h76 h75 h0
  simp only [h95,h78,h77,h76,h75,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenConeTRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[11]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTRow12 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitT[12]! v = sevenT (fun j : Fin 37 => x j.val) 1 (x 5) (12:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenConeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeTActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=13) sevenConeLitT v =
      (fun i : Fin 13 => sevenT (fun j : Fin 37 => x j.val) 1 (x 5) i) := by
  funext i
  fin_cases i
  · exact sevenConeTRow00 x v hg
  · exact sevenConeTRow01 x v hg
  · exact sevenConeTRow02 x v hg
  · exact sevenConeTRow03 x v hg
  · exact sevenConeTRow04 x v hg
  · exact sevenConeTRow05 x v hg
  · exact sevenConeTRow06 x v hg
  · exact sevenConeTRow07 x v hg
  · exact sevenConeTRow08 x v hg
  · exact sevenConeTRow09 x v hg
  · exact sevenConeTRow10 x v hg
  · exact sevenConeTRow11 x v hg
  · exact sevenConeTRow12 x v hg

#print axioms sevenConeTActualVec
end
end ChapterSixVolume
end
