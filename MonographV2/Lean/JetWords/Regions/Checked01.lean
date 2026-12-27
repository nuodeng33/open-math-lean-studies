import JetWords.Regions.Rows01
import JetWords.CaseV01.Result

-- JetWords.CaseV01.Checked.lean
section
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem actual_rows : SevenCentralRowsExact 0 sevenMode01Data := actual_rows_of_accepts passed
#print axioms actual_rows

theorem actual_box : SevenCentralCheckedBox 0 :=
  sevenMode01CheckedBox_of_rows actual_rows
#print axioms actual_box

end JetWords.CaseV01
end
