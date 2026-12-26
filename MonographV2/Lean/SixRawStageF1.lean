import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_F_step_5 : rawTauFStep rawLit_Fstages[5]! 5=rawLit_Fstages[6]!:=by decide +kernel
theorem raw_F_step_6 : rawTauFStep rawLit_Fstages[6]! 6=rawLit_Fstages[7]!:=by decide +kernel
theorem raw_F_step_7 : rawTauFStep rawLit_Fstages[7]! 7=rawLit_Fstages[8]!:=by decide +kernel
theorem raw_F_step_8 : rawTauFStep rawLit_Fstages[8]! 8=rawLit_Fstages[9]!:=by decide +kernel
theorem raw_F_step_9 : rawTauFStep rawLit_Fstages[9]! 9=rawLit_Fstages[10]!:=by decide +kernel

end
end ChapterSixVolume
