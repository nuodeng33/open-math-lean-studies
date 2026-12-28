import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert11 (j k:Fin 35) :
   (11:Fin 35)<j → j<k → eligible 11 j k → test 11 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
