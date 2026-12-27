import JetWords.Regions.Rows03
import JetWords.Slim.V03.CheckedResult

-- JetWords.CaseV03.Checked.lean
section
namespace JetWords.CaseV03
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 2 sevenMode03Data := actual_rows_of_accepts (from_checked Slim.V03.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 2 :=
  sevenMode03CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV03
end
