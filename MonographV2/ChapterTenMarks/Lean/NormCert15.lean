import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert15 (j k:Fin 35) :
   (15:Fin 35)<j → j<k → eligible 15 j k → test 15 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
