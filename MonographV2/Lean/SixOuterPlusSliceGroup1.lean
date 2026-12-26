import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_slice128_192 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 128 64:=by decide +kernel
#print axioms sixOuterPlus_slice128_192

theorem sixOuterPlus_slice192_256 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 192 64:=by decide +kernel
#print axioms sixOuterPlus_slice192_256

end ChapterSixVolume
