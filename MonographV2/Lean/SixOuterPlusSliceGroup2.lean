import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_slice256_320 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 256 64:=by decide +kernel
#print axioms sixOuterPlus_slice256_320

theorem sixOuterPlus_slice320_384 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 320 64:=by decide +kernel
#print axioms sixOuterPlus_slice320_384

end ChapterSixVolume
