import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert26 (j k:Fin 35) :
   (26:Fin 35)<j → j<k → eligible 26 j k → test 26 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
