import SixOuterPlusSliceGroup0
import SixOuterPlusSliceGroup1
import SixOuterPlusSliceGroup2
import SixOuterPlusSliceGroup3
import SixOuterPlusSliceGroup4
import SixOuterPlusSliceGroup5
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_before723:GraphFamilyBefore sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720 723:=by
  have h0:=graphFamilyBefore_zero sixTauOps sixOuterPlusOps sixOuterPlusMapFn 720
  have h64:=graphFamilyBefore_extend h0 sixOuterPlus_slice0_64
  have h128:=graphFamilyBefore_extend h64 sixOuterPlus_slice64_128
  have h192:=graphFamilyBefore_extend h128 sixOuterPlus_slice128_192
  have h256:=graphFamilyBefore_extend h192 sixOuterPlus_slice192_256
  have h320:=graphFamilyBefore_extend h256 sixOuterPlus_slice256_320
  have h384:=graphFamilyBefore_extend h320 sixOuterPlus_slice320_384
  have h448:=graphFamilyBefore_extend h384 sixOuterPlus_slice384_448
  have h512:=graphFamilyBefore_extend h448 sixOuterPlus_slice448_512
  have h576:=graphFamilyBefore_extend h512 sixOuterPlus_slice512_576
  have h640:=graphFamilyBefore_extend h576 sixOuterPlus_slice576_640
  have h704:=graphFamilyBefore_extend h640 sixOuterPlus_slice640_704
  have h723:=graphFamilyBefore_extend h704 sixOuterPlus_slice704_723
  exact h723

theorem sixOuterPlus_topological : GraphTopological sixOuterPlusOps :=
  graphFamilyBefore_topological (show sixOuterPlusOps.size=723 from by decide +kernel) sixOuterPlus_before723

theorem sixOuterPlus_embeds : GraphEmbedding sixTauOps sixOuterPlusOps sixOuterPlusMapFn :=
  graphFamilyBefore_embedding (show sixTauOps.size=720 from by decide +kernel) (by decide:720≤723) sixOuterPlus_before723

#print axioms sixOuterPlus_before723
#print axioms sixOuterPlus_topological
#print axioms sixOuterPlus_embeds
end ChapterSixVolume
