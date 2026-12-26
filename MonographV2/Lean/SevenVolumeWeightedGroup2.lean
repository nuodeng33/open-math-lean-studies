import VolumeGrid.Slice07
import VolumeGrid.Slice08
import VolumeGrid.Slice09
import VolumeGrid.Slice10
import VolumeGrid.Slice11
import VolumeGrid.Slice12
import SevenVolumeWeightedAbstract
namespace ChapterSixVolume
attribute [local irreducible] losses contribution
set_option maxHeartbeats 1000000
def weightedGroup2 : Nat := weightedGroup2Of losses
theorem weightedGroup2_exact : weightedGroup2Of losses = 386799235265019469065 := weightedGroup2_abstract losses loss_exact_07 loss_exact_08 loss_exact_09 loss_exact_10 loss_exact_11 loss_exact_12
-- Separate audit after strict + independent replay, to isolate the source of resource exhaustion.
end ChapterSixVolume
