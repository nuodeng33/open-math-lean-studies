import JetWords.Regions.Rows00
import JetWords.CaseV00.Result

-- JetWords.CaseV00.Checked.lean
section
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenMode0AllRows := actual_rows_of_accepts passed
#print axioms actual_rows

end JetWords.CaseV00
end
