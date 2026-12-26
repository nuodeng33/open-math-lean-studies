import SixOuterGraphData
import SixGraphFamilyChunks
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Representative original 64-node slice includes real arithmetic
preprocessing and exact graph nodes, not merely raw input positions. -/
theorem sixOuterMinus_slice64_128:
    GraphFamilySlice sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 64 64:=by
  decide +kernel

#print axioms sixOuterMinus_slice64_128
end ChapterSixVolume
