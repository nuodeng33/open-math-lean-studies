import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_slice704_726 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 704 22:=by decide +kernel
#print axioms sixOuterMinus_slice704_726

end ChapterSixVolume
