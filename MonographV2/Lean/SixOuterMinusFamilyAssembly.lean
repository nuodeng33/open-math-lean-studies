import SixOuterMinusSlice64
import SixOuterMinusSliceGroup0
import SixOuterMinusSliceGroup1
import SixOuterMinusSliceGroup2
import SixOuterMinusSliceGroup3
import SixOuterMinusSliceGroup4
import SixOuterMinusSliceGroup5
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterMinus_before726:GraphFamilyBefore sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720 726:=by
  have h0:=graphFamilyBefore_zero sixTauOps sixOuterMinusOps sixOuterMinusMapFn 720
  have h64:=graphFamilyBefore_extend h0 sixOuterMinus_slice0_64
  have h128:=graphFamilyBefore_extend h64 sixOuterMinus_slice64_128
  have h192:=graphFamilyBefore_extend h128 sixOuterMinus_slice128_192
  have h256:=graphFamilyBefore_extend h192 sixOuterMinus_slice192_256
  have h320:=graphFamilyBefore_extend h256 sixOuterMinus_slice256_320
  have h384:=graphFamilyBefore_extend h320 sixOuterMinus_slice320_384
  have h448:=graphFamilyBefore_extend h384 sixOuterMinus_slice384_448
  have h512:=graphFamilyBefore_extend h448 sixOuterMinus_slice448_512
  have h576:=graphFamilyBefore_extend h512 sixOuterMinus_slice512_576
  have h640:=graphFamilyBefore_extend h576 sixOuterMinus_slice576_640
  have h704:=graphFamilyBefore_extend h640 sixOuterMinus_slice640_704
  have h726:=graphFamilyBefore_extend h704 sixOuterMinus_slice704_726
  exact h726

theorem sixOuterMinus_topological : GraphTopological sixOuterMinusOps :=
  graphFamilyBefore_topological (show sixOuterMinusOps.size=726 from by decide +kernel) sixOuterMinus_before726

theorem sixOuterMinus_embeds : GraphEmbedding sixTauOps sixOuterMinusOps sixOuterMinusMapFn :=
  graphFamilyBefore_embedding (show sixTauOps.size=720 from by decide +kernel) (by decide:720≤726) sixOuterMinus_before726

#print axioms sixOuterMinus_before726
#print axioms sixOuterMinus_topological
#print axioms sixOuterMinus_embeds
end ChapterSixVolume
