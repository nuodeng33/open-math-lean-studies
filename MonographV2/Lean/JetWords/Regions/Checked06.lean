import JetWords.Regions.Rows06
import JetWords.Slim.V06.CheckedResult

-- JetWords.CaseV06.Checked.lean
section
namespace JetWords.CaseV06
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 5 sevenMode06Data := actual_rows_of_accepts (from_checked Slim.V06.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 5 :=
  sevenMode06CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV06
end
