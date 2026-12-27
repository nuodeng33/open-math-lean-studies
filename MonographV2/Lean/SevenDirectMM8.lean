import SevenRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def sevenRawValue {g : Array GraphOp} (r : RawOnly g) (v : ℕ → ℝ) : ℝ :=
  match r.code with
  | none => 0
  | some a => a.eval v

def sevenLiteralVec {g : Array GraphOp} {n : ℕ}
    (s : Array (RawOnly g)) (v : ℕ → ℝ) : Fin n → ℝ :=
  fun i => sevenRawValue s[i.val]! v

/-- Exact split coefficient from the original graph, including odd-odd translated terms. -/
theorem sevenConeMM8Actual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitMM[8]! v =
      convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v)
        (sevenLiteralVec (n:=13) sevenConeLitM v) 8 := by
  change v 283 = _
  have h283 := hg 283 (.add 135 250) (by decide +kernel)
  have h250 := hg 250 (.add 176 246) (by decide +kernel)
  have h246 := hg 246 (.add 129 232) (by decide +kernel)
  have h232 := hg 232 (.add 147 214) (by decide +kernel)
  have h214 := hg 214 (.add 207 213) (by decide +kernel)
  have h213 := hg 213 (.mul 74 210) (by decide +kernel)
  have h210 := hg 210 (.mul 106 106) (by decide +kernel)
  have h207 := hg 207 (.add 167 191) (by decide +kernel)
  have h191 := hg 191 (.add 177 190) (by decide +kernel)
  have h190 := hg 190 (.mul 7 7) (by decide +kernel)
  have h177 := hg 177 (.add 168 176) (by decide +kernel)
  have h176 := hg 176 (.mul 74 173) (by decide +kernel)
  have h173 := hg 173 (.mul 93 105) (by decide +kernel)
  have h168 := hg 168 (.add 148 167) (by decide +kernel)
  have h167 := hg 167 (.mul 73 166) (by decide +kernel)
  have h166 := hg 166 (.mul 105 106) (by decide +kernel)
  have h148 := hg 148 (.add 136 147) (by decide +kernel)
  have h147 := hg 147 (.mul 8 107) (by decide +kernel)
  have h136 := hg 136 (.add 129 135) (by decide +kernel)
  have h135 := hg 135 (.mul 74 133) (by decide +kernel)
  have h133 := hg 133 (.mul 9 94) (by decide +kernel)
  have h129 := hg 129 (.mul 73 128) (by decide +kernel)
  have h128 := hg 128 (.mul 9 93) (by decide +kernel)
  simp only [graphOpReal] at h283 h250 h246 h232 h214 h213 h210 h207 h191 h190 h177 h176 h173 h168 h167 h166 h148 h147 h136 h135 h133 h129 h128
  simp only [h283,h250,h246,h232,h214,h213,h210,h207,h191,h190,h177,h176,h173,h168,h167,h166,h148,h147,h136,h135,h133,h129,h128]
  norm_num [convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenLiteralVec,sevenRawValue,sevenConeLitM,RawOnly.rat,RawSymbol.eval]
  ring

/-- Exact split coefficient from the original graph, including odd-odd translated terms. -/
theorem sevenCubeMM8Actual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitMM[8]! v =
      convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v)
        (sevenLiteralVec (n:=13) sevenCubeLitM v) 8 := by
  change v 268 = _
  have h268 := hg 268 (.add 129 237) (by decide +kernel)
  have h237 := hg 237 (.add 167 233) (by decide +kernel)
  have h233 := hg 233 (.add 124 219) (by decide +kernel)
  have h219 := hg 219 (.add 141 203) (by decide +kernel)
  have h203 := hg 203 (.add 197 202) (by decide +kernel)
  have h202 := hg 202 (.mul 37 200) (by decide +kernel)
  have h200 := hg 200 (.mul 105 105) (by decide +kernel)
  have h197 := hg 197 (.add 159 181) (by decide +kernel)
  have h181 := hg 181 (.add 168 180) (by decide +kernel)
  have h180 := hg 180 (.mul 7 7) (by decide +kernel)
  have h168 := hg 168 (.add 160 167) (by decide +kernel)
  have h167 := hg 167 (.mul 37 165) (by decide +kernel)
  have h165 := hg 165 (.mul 92 104) (by decide +kernel)
  have h160 := hg 160 (.add 142 159) (by decide +kernel)
  have h159 := hg 159 (.mul 104 105) (by decide +kernel)
  have h142 := hg 142 (.add 130 141) (by decide +kernel)
  have h141 := hg 141 (.mul 8 106) (by decide +kernel)
  have h130 := hg 130 (.add 124 129) (by decide +kernel)
  have h129 := hg 129 (.mul 37 128) (by decide +kernel)
  have h128 := hg 128 (.mul 9 93) (by decide +kernel)
  have h124 := hg 124 (.mul 9 92) (by decide +kernel)
  simp only [graphOpReal] at h268 h237 h233 h219 h203 h202 h200 h197 h181 h180 h168 h167 h165 h160 h159 h142 h141 h130 h129 h128 h124
  simp only [h268,h237,h233,h219,h203,h202,h200,h197,h181,h180,h168,h167,h165,h160,h159,h142,h141,h130,h129,h128,h124]
  norm_num [convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenLiteralVec,sevenRawValue,sevenCubeLitM,RawOnly.rat,RawSymbol.eval]
  ring

#print axioms sevenConeMM8Actual
#print axioms sevenCubeMM8Actual
end
end ChapterSixVolume
