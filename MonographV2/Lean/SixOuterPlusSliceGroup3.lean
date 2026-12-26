import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_slice384_448 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 384 64:=by decide +kernel
#print axioms sixOuterPlus_slice384_448

theorem sixOuterPlus_slice448_512 : GraphFamilySlice sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 448 64:=by decide +kernel
#print axioms sixOuterPlus_slice448_512

end ChapterSixVolume
