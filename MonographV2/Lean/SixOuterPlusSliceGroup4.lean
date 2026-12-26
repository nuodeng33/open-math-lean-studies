import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_slice512_576 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 512 64:=by decide +kernel
#print axioms sixOuterPlus_slice512_576

theorem sixOuterPlus_slice576_640 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 576 64:=by decide +kernel
#print axioms sixOuterPlus_slice576_640

end ChapterSixVolume
