import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_slice0_64 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 0 64:=by decide +kernel
#print axioms sixOuterMinus_slice0_64

theorem sixOuterMinus_slice128_192 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 128 64:=by decide +kernel
#print axioms sixOuterMinus_slice128_192

end ChapterSixVolume
