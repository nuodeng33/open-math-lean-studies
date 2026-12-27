import JetWords.Regions.Rows08
import JetWords.Slim.V08.CheckedResult

-- JetWords.CaseV08.Checked.lean
section
namespace JetWords.CaseV08
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 7 sevenMode08Data := actual_rows_of_accepts (from_checked Slim.V08.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 7 :=
  sevenMode08CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV08
end
