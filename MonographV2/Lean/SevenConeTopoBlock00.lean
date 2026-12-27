import SevenConeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenConeTopoPart01 : graphTopoRange sevenConeOps 64 64=true := by
  decide +kernel
#print axioms sevenConeTopoPart01
theorem sevenConeTopoPart02 : graphTopoRange sevenConeOps 128 64=true := by
  decide +kernel
#print axioms sevenConeTopoPart02
theorem sevenConeTopoPart03 : graphTopoRange sevenConeOps 192 64=true := by
  decide +kernel
#print axioms sevenConeTopoPart03
theorem sevenConeTopoPart04 : graphTopoRange sevenConeOps 256 64=true := by
  decide +kernel
#print axioms sevenConeTopoPart04
theorem sevenConeTopoPart05 : graphTopoRange sevenConeOps 320 64=true := by
  decide +kernel
#print axioms sevenConeTopoPart05
theorem sevenConeTopoPart06 : graphTopoRange sevenConeOps 384 64=true := by
  decide +kernel
#print axioms sevenConeTopoPart06
end ChapterSixVolume
