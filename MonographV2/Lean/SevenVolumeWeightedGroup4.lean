import VolumeGrid.Slice19
import VolumeGrid.Slice20
import VolumeGrid.Slice21
import VolumeGrid.Slice22
import VolumeGrid.Slice23
import VolumeGrid.Slice24
import SevenVolumeWeightedAbstract
namespace ChapterSixVolume
attribute [local irreducible] losses contribution
set_option maxHeartbeats 1000000
def weightedGroup4 : Nat := weightedGroup4Of losses
theorem weightedGroup4_exact : weightedGroup4Of losses = 2381411461289589142480 := weightedGroup4_abstract losses loss_exact_19 loss_exact_20 loss_exact_21 loss_exact_22 loss_exact_23 loss_exact_24
-- Separate audit after strict + independent replay, to isolate the source of resource exhaustion.
end ChapterSixVolume
