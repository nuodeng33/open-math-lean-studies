import SevenCubeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopoPart12:
    graphTopoRange sevenCubeOps 768 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart12
theorem sevenCubeTopoPart13:
    graphTopoRange sevenCubeOps 832 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart13
theorem sevenCubeTopoPart14:
    graphTopoRange sevenCubeOps 896 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart14
theorem sevenCubeTopoPart15:
    graphTopoRange sevenCubeOps 960 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart15
theorem sevenCubeTopoPart16:
    graphTopoRange sevenCubeOps 1024 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart16
theorem sevenCubeTopoPart17:
    graphTopoRange sevenCubeOps 1088 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart17
end ChapterSixVolume
