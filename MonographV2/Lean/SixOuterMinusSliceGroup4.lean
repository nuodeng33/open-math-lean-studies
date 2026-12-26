import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_slice576_640 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 576 64:=by decide +kernel
#print axioms sixOuterMinus_slice576_640

theorem sixOuterMinus_slice640_704 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 640 64:=by decide +kernel
#print axioms sixOuterMinus_slice640_704

end ChapterSixVolume
