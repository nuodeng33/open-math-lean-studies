import JetWords.Regions.Rows10
import JetWords.Slim.V10.CheckedResult

-- JetWords.CaseV10.Checked.lean
section
namespace JetWords.CaseV10
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 9 sevenMode10Data := actual_rows_of_accepts (from_checked Slim.V10.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 9 :=
  sevenMode10CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV10
end
