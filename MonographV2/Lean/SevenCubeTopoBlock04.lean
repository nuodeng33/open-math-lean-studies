import SevenCubeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopoPart24:
    graphTopoRange sevenCubeOps 1536 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart24
theorem sevenCubeTopoPart25:
    graphTopoRange sevenCubeOps 1600 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart25
theorem sevenCubeTopoPart26:
    graphTopoRange sevenCubeOps 1664 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart26
theorem sevenCubeTopoPart27:
    graphTopoRange sevenCubeOps 1728 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart27
theorem sevenCubeTopoPart28:
    graphTopoRange sevenCubeOps 1792 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart28
theorem sevenCubeTopoPart29:
    graphTopoRange sevenCubeOps 1856 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart29
end ChapterSixVolume
