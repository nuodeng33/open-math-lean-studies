import ChamberLabelBridge
import Mathlib.Data.Set.Card
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber
noncomputable section
def ordinaryPairs : Finset (Fin 35 × Fin 35) := Finset.univ.filter
    (fun p=>p.1<p.2 ∧ 5≤(labels3 p.1∪labels3 p.2).card)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem ordinaryPairs_card : ordinaryPairs.card=385 := by decide +kernel
#print axioms ordinaryPairs_card
end
end Chapter10.WeakJacobian.Paper.Pert
