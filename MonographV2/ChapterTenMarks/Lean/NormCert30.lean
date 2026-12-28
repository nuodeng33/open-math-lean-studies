import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert30 (j k:Fin 35) :
   (30:Fin 35)<j → j<k → eligible 30 j k → test 30 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
