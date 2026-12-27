import JetWords.CaseV00.Stage12
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

theorem evaluated : evaluate m xs sevenConeOps = s2263 := finish checked2263 (by decide +kernel)
theorem passed : accepts m xs sevenConeOps sevenConeEnds d = true := by
  dsimp only [accepts]
  rw [evaluated]
  decide +kernel
#print axioms passed
end JetWords.CaseV00
