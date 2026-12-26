import VolumeGrid.Slice13
import VolumeGrid.Slice14
import VolumeGrid.Slice15
import VolumeGrid.Slice16
import VolumeGrid.Slice17
import VolumeGrid.Slice18
import SevenVolumeWeightedAbstract
namespace ChapterSixVolume
attribute [local irreducible] losses contribution
set_option maxHeartbeats 1000000
def weightedGroup3 : Nat := weightedGroup3Of losses
theorem weightedGroup3_exact : weightedGroup3Of losses = 1126295907958758527920 := weightedGroup3_abstract losses loss_exact_13 loss_exact_14 loss_exact_15 loss_exact_16 loss_exact_17 loss_exact_18
-- Separate audit after strict + independent replay, to isolate the source of resource exhaustion.
end ChapterSixVolume
