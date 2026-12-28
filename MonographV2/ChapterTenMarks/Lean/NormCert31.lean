import ChamberInt
namespace Perturbed.Chamber
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem cert31 (j k:Fin 35) :
   (31:Fin 35)<j → j<k → eligible 31 j k → test 31 j k := by
  revert j k; decide +kernel
end Perturbed.Chamber
