import VolumeGrid.Slice01
import VolumeGrid.Slice02
import VolumeGrid.Slice03
import VolumeGrid.Slice04
import VolumeGrid.Slice05
import VolumeGrid.Slice06
import SevenVolumeWeightedAbstract
namespace ChapterSixVolume
attribute [local irreducible] losses contribution
set_option maxHeartbeats 1000000
def weightedGroup1 : Nat := weightedGroup1Of losses
theorem weightedGroup1_exact : weightedGroup1Of losses = 52255714712745706054 := weightedGroup1_abstract losses loss_exact_01 loss_exact_02 loss_exact_03 loss_exact_04 loss_exact_05 loss_exact_06
-- Separate audit after strict + independent replay, to isolate the source of resource exhaustion.
end ChapterSixVolume
