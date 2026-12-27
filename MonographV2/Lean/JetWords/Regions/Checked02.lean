import JetWords.Regions.Rows02
import JetWords.Slim.V02.CheckedResult

-- JetWords.CaseV02.Checked.lean
section
namespace JetWords.CaseV02
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 1 sevenMode02Data := actual_rows_of_accepts (from_checked Slim.V02.Checked.passed)
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 1 :=
  sevenMode02CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV02
end
