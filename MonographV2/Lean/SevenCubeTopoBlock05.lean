import SevenCubeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopoPart30:
    graphTopoRange sevenCubeOps 1920 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart30
theorem sevenCubeTopoPart31:
    graphTopoRange sevenCubeOps 1984 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart31
theorem sevenCubeTopoPart32:
    graphTopoRange sevenCubeOps 2048 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart32
end ChapterSixVolume
