import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_F_step_10 : rawTauFStep rawLit_Fstages[10]! 10=rawLit_Fstages[11]!:=by decide +kernel
theorem raw_F_step_11 : rawTauFStep rawLit_Fstages[11]! 11=rawLit_Fstages[12]!:=by decide +kernel
theorem raw_F_step_12 : rawTauFStep rawLit_Fstages[12]! 12=rawLit_Fstages[13]!:=by decide +kernel
theorem raw_F_step_13 : rawTauFStep rawLit_Fstages[13]! 13=rawLit_Fstages[14]!:=by decide +kernel
theorem raw_F_step_14 : rawTauFStep rawLit_Fstages[14]! 14=rawLit_Fstages[15]!:=by decide +kernel

end
end ChapterSixVolume
