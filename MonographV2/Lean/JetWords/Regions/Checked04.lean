import JetWords.Regions.Rows04
import JetWords.Slim.V04.CheckedResult

-- JetWords.CaseV04.Checked.lean
section
namespace JetWords.CaseV04
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 3 sevenMode04Data := actual_rows_of_accepts (from_checked Slim.V04.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 3 :=
  sevenMode04CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV04
end
