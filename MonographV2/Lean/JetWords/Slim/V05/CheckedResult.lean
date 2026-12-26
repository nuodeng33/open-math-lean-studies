import JetWords.Slim.V05.Checked04
namespace JetWords.Slim.V05.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000
theorem evaluated : evaluate m xs sevenCubeOps = s2107 := finish checked2107 (by decide +kernel)
theorem passed : accepts m xs sevenCubeOps sevenCubeEnds d = true := by
  dsimp only [accepts]
  rw [evaluated]
  decide +kernel
#print axioms passed
end JetWords.Slim.V05.Checked
