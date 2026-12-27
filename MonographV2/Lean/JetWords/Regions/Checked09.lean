import JetWords.Regions.Rows09
import JetWords.Slim.V09.CheckedResult

-- JetWords.CaseV09.Checked.lean
section
namespace JetWords.CaseV09
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 8 sevenMode09Data := actual_rows_of_accepts (from_checked Slim.V09.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 8 :=
  sevenMode09CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV09
end
