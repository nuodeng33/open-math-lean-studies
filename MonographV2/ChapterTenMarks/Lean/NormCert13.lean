import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert13 (j k:Fin 35) :
   (13:Fin 35)<j → j<k → eligible 13 j k → test 13 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
