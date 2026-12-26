import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_slice640_704 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 640 64:=by decide +kernel
#print axioms sixOuterPlus_slice640_704

theorem sixOuterPlus_slice704_723 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 704 19:=by decide +kernel
#print axioms sixOuterPlus_slice704_723

end ChapterSixVolume
