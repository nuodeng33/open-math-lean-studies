import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_slice0_64 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 0 64:=by decide +kernel
#print axioms sixOuterPlus_slice0_64

theorem sixOuterPlus_slice64_128 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 64 64:=by decide +kernel
#print axioms sixOuterPlus_slice64_128

end ChapterSixVolume
