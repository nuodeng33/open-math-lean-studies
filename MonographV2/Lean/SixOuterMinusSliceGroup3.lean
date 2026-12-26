import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_slice448_512 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 448 64:=by decide +kernel
#print axioms sixOuterMinus_slice448_512

theorem sixOuterMinus_slice512_576 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 512 64:=by decide +kernel
#print axioms sixOuterMinus_slice512_576

end ChapterSixVolume
