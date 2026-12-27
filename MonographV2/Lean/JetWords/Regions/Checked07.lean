import JetWords.Regions.Rows07
import JetWords.Slim.V07.CheckedResult

-- JetWords.CaseV07.Checked.lean
section
namespace JetWords.CaseV07
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 6 sevenMode07Data := actual_rows_of_accepts (from_checked Slim.V07.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 6 :=
  sevenMode07CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV07
end
