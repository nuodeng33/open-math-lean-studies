import SevenCubeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopoPart00:
    graphTopoRange sevenCubeOps 0 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart00
theorem sevenCubeTopoPart01:
    graphTopoRange sevenCubeOps 64 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart01
theorem sevenCubeTopoPart02:
    graphTopoRange sevenCubeOps 128 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart02
theorem sevenCubeTopoPart03:
    graphTopoRange sevenCubeOps 192 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart03
theorem sevenCubeTopoPart04:
    graphTopoRange sevenCubeOps 256 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart04
theorem sevenCubeTopoPart05:
    graphTopoRange sevenCubeOps 320 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart05
end ChapterSixVolume
