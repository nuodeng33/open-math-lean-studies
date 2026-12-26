import SevenVolumeWeightedGroup1
import SevenVolumeWeightedGroup2
import SevenVolumeWeightedGroup3
import SevenVolumeWeightedGroup4
import Mathlib.Tactic
namespace ChapterSixVolume
noncomputable section
attribute [local irreducible] losses contribution
set_option maxHeartbeats 1000000
def weightedLoss : ℕ := weightedGroup1Of losses + weightedGroup2Of losses + weightedGroup3Of losses + weightedGroup4Of losses
private theorem weightedLoss_abstract (a b c d : ℕ)
    (ha : a = 52255714712745706054) (hb : b = 386799235265019469065)
    (hc : c = 1126295907958758527920) (hd : d = 2381411461289589142480) :
    a+b+c+d = 3946762319226112845519 := by
  rw [ha,hb,hc,hd]
theorem weightedLoss_exact : weightedGroup1Of losses + weightedGroup2Of losses + weightedGroup3Of losses + weightedGroup4Of losses = 3946762319226112845519 := weightedLoss_abstract _ _ _ _ weightedGroup1_exact weightedGroup2_exact weightedGroup3_exact weightedGroup4_exact
def finalUncoveredOf (z : Nat) : ℚ := 2*(707107/1000000)^3*(1/2880)*(z:ℚ)/(3*24^3*820*24*(U:ℚ))
def finalUncovered : ℚ := finalUncoveredOf weightedLoss
private theorem finalUncovered_num : finalUncoveredOf 3946762319226112845519 = 465130831745199840262420942096072294439/26921617852495350988800000000000000000000 := by norm_num [finalUncoveredOf,U]
theorem finalUncovered_exact : finalUncoveredOf (weightedGroup1Of losses + weightedGroup2Of losses + weightedGroup3Of losses + weightedGroup4Of losses) = 465130831745199840262420942096072294439/26921617852495350988800000000000000000000 := (congrArg finalUncoveredOf weightedLoss_exact).trans finalUncovered_num
private theorem finalUncovered_num_lt : (465130831745199840262420942096072294439/26921617852495350988800000000000000000000:ℚ) < 17278/1000000 := by norm_num
theorem finalUncovered_strict : finalUncoveredOf (weightedGroup1Of losses + weightedGroup2Of losses + weightedGroup3Of losses + weightedGroup4Of losses) < 17278/1000000 :=
  lt_of_eq_of_lt finalUncovered_exact finalUncovered_num_lt
-- Run the axiom audit separately after strict compilation and independent replay.
end
end ChapterSixVolume
