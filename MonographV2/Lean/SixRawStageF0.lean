import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_F_init : (Array.replicate 21 (0:TauRaw))=rawLit_Fstages[0]!:=by decide +kernel
theorem raw_F_step_0 : rawTauFStep rawLit_Fstages[0]! 0=rawLit_Fstages[1]!:=by decide +kernel
theorem raw_F_step_1 : rawTauFStep rawLit_Fstages[1]! 1=rawLit_Fstages[2]!:=by decide +kernel
theorem raw_F_step_2 : rawTauFStep rawLit_Fstages[2]! 2=rawLit_Fstages[3]!:=by decide +kernel
theorem raw_F_step_3 : rawTauFStep rawLit_Fstages[3]! 3=rawLit_Fstages[4]!:=by decide +kernel
theorem raw_F_step_4 : rawTauFStep rawLit_Fstages[4]! 4=rawLit_Fstages[5]!:=by decide +kernel

end
end ChapterSixVolume
