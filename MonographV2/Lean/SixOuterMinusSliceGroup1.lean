import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_slice192_256 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 192 64:=by decide +kernel
#print axioms sixOuterMinus_slice192_256

theorem sixOuterMinus_slice256_320 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 256 64:=by decide +kernel
#print axioms sixOuterMinus_slice256_320

end ChapterSixVolume
