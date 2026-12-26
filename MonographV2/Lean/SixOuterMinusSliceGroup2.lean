import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_slice320_384 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 320 64:=by decide +kernel
#print axioms sixOuterMinus_slice320_384

theorem sixOuterMinus_slice384_448 : GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 384 64:=by decide +kernel
#print axioms sixOuterMinus_slice384_448

end ChapterSixVolume
