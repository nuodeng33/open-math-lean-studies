import SevenCubeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopoPart06:
    graphTopoRange sevenCubeOps 384 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart06
theorem sevenCubeTopoPart07:
    graphTopoRange sevenCubeOps 448 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart07
theorem sevenCubeTopoPart08:
    graphTopoRange sevenCubeOps 512 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart08
theorem sevenCubeTopoPart09:
    graphTopoRange sevenCubeOps 576 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart09
theorem sevenCubeTopoPart10:
    graphTopoRange sevenCubeOps 640 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart10
theorem sevenCubeTopoPart11:
    graphTopoRange sevenCubeOps 704 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart11
end ChapterSixVolume
