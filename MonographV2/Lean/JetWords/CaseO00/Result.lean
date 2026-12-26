import JetWords.CaseO00.Data
namespace JetWords.CaseO00
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

theorem passed : accepts m xs sixTauOps sixTauEnds d = true := by decide +kernel
#print axioms passed
end JetWords.CaseO00
