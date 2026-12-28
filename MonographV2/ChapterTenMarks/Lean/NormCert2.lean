import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert2 (j k:Fin 35) :
   (2:Fin 35)<j → j<k → eligible 2 j k → test 2 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
