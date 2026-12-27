import SevenCubeTopoBlock00
import SevenCubeTopoBlock01
import SevenCubeTopoBlock02
import SevenCubeTopoBlock03
import SevenCubeTopoBlock04
import SevenCubeTopoBlock05
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeGraphTopological:GraphTopological sevenCubeOps:=by
  apply sevenCubeTopo_from_chunks
  intro i
  fin_cases i
  · exact sevenCubeTopoPart00
  · exact sevenCubeTopoPart01
  · exact sevenCubeTopoPart02
  · exact sevenCubeTopoPart03
  · exact sevenCubeTopoPart04
  · exact sevenCubeTopoPart05
  · exact sevenCubeTopoPart06
  · exact sevenCubeTopoPart07
  · exact sevenCubeTopoPart08
  · exact sevenCubeTopoPart09
  · exact sevenCubeTopoPart10
  · exact sevenCubeTopoPart11
  · exact sevenCubeTopoPart12
  · exact sevenCubeTopoPart13
  · exact sevenCubeTopoPart14
  · exact sevenCubeTopoPart15
  · exact sevenCubeTopoPart16
  · exact sevenCubeTopoPart17
  · exact sevenCubeTopoPart18
  · exact sevenCubeTopoPart19
  · exact sevenCubeTopoPart20
  · exact sevenCubeTopoPart21
  · exact sevenCubeTopoPart22
  · exact sevenCubeTopoPart23
  · exact sevenCubeTopoPart24
  · exact sevenCubeTopoPart25
  · exact sevenCubeTopoPart26
  · exact sevenCubeTopoPart27
  · exact sevenCubeTopoPart28
  · exact sevenCubeTopoPart29
  · exact sevenCubeTopoPart30
  · exact sevenCubeTopoPart31
  · exact sevenCubeTopoPart32
#print axioms sevenCubeGraphTopological
end ChapterSixVolume
