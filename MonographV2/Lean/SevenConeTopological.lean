import SevenConeTopoBlock00
import SevenConeTopoBlock01
import SevenConeTopoBlock02
import SevenConeTopoBlock03
import SevenConeTopoBlock04
import SevenConeTopoBlock05
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenConeGraphTopological : GraphTopological sevenConeOps := by
  apply sevenConeTopo_from_chunks
  intro i
  fin_cases i
  · exact sevenConeTopoPart00
  · exact sevenConeTopoPart01
  · exact sevenConeTopoPart02
  · exact sevenConeTopoPart03
  · exact sevenConeTopoPart04
  · exact sevenConeTopoPart05
  · exact sevenConeTopoPart06
  · exact sevenConeTopoPart07
  · exact sevenConeTopoPart08
  · exact sevenConeTopoPart09
  · exact sevenConeTopoPart10
  · exact sevenConeTopoPart11
  · exact sevenConeTopoPart12
  · exact sevenConeTopoPart13
  · exact sevenConeTopoPart14
  · exact sevenConeTopoPart15
  · exact sevenConeTopoPart16
  · exact sevenConeTopoPart17
  · exact sevenConeTopoPart18
  · exact sevenConeTopoPart19
  · exact sevenConeTopoPart20
  · exact sevenConeTopoPart21
  · exact sevenConeTopoPart22
  · exact sevenConeTopoPart23
  · exact sevenConeTopoPart24
  · exact sevenConeTopoPart25
  · exact sevenConeTopoPart26
  · exact sevenConeTopoPart27
  · exact sevenConeTopoPart28
  · exact sevenConeTopoPart29
  · exact sevenConeTopoPart30
  · exact sevenConeTopoPart31
  · exact sevenConeTopoPart32
  · exact sevenConeTopoPart33
  · exact sevenConeTopoPart34
  · exact sevenConeTopoPart35
#print axioms sevenConeGraphTopological
end ChapterSixVolume
