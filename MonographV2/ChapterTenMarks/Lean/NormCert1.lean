import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert1 (j k:Fin 35) :
   (1:Fin 35)<j → j<k → eligible 1 j k → test 1 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
