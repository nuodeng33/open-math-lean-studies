import SevenCubeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopoPart18:
    graphTopoRange sevenCubeOps 1152 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart18
theorem sevenCubeTopoPart19:
    graphTopoRange sevenCubeOps 1216 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart19
theorem sevenCubeTopoPart20:
    graphTopoRange sevenCubeOps 1280 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart20
theorem sevenCubeTopoPart21:
    graphTopoRange sevenCubeOps 1344 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart21
theorem sevenCubeTopoPart22:
    graphTopoRange sevenCubeOps 1408 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart22
theorem sevenCubeTopoPart23:
    graphTopoRange sevenCubeOps 1472 64=true:=by decide +kernel
#print axioms sevenCubeTopoPart23
end ChapterSixVolume
