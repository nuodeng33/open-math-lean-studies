import JetWords.Regions.Rows05
import JetWords.Slim.V05.CheckedResult

-- JetWords.CaseV05.Checked.lean
section
namespace JetWords.CaseV05
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 4 sevenMode05Data := actual_rows_of_accepts (from_checked Slim.V05.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 4 :=
  sevenMode05CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV05
end
