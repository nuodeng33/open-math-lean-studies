import JetWords.Central
import JetWords.CaseS00.Result
namespace JetWords.CaseS00
open ChapterSixVolume
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 40000

def actualBox : SixBoxAffine := ⟨sixTau00Centers,sixTau00Rows,d.radius,d.matrix,sixTau00InverseRaw,d.denominator⟩

theorem matchBox : JetWords.Six.Calibrated 720 actualBox xs := by
  decide +kernel

theorem verifiedBox : SixCentralBoxChecks actualBox 0 := by
  constructor <;> decide +kernel

theorem exactChart : JetWords.Six.Central 0 :=
  JetWords.Six.make_central 0 actualBox xs verifiedBox matchBox passed

#print axioms matchBox
#print axioms verifiedBox
#print axioms exactChart
end
end JetWords.CaseS00
