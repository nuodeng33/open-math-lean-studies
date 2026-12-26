import JetWords.CaseS00.Data
namespace JetWords.CaseS00
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

theorem passed : accepts m xs sixTauOps sixTauEnds d = true := by decide +kernel
#print axioms passed
end JetWords.CaseS00
