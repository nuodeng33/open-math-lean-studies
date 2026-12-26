import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_F_step_15 : rawTauFStep rawLit_Fstages[15]! 15=rawLit_Fstages[16]!:=by decide +kernel
theorem raw_F_step_16 : rawTauFStep rawLit_Fstages[16]! 16=rawLit_Fstages[17]!:=by decide +kernel
theorem raw_F_step_17 : rawTauFStep rawLit_Fstages[17]! 17=rawLit_Fstages[18]!:=by decide +kernel
theorem raw_F_step_18 : rawTauFStep rawLit_Fstages[18]! 18=rawLit_Fstages[19]!:=by decide +kernel
theorem raw_F_step_19 : rawTauFStep rawLit_Fstages[19]! 19=rawLit_Fstages[20]!:=by decide +kernel


end
end ChapterSixVolume
