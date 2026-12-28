import ChamberInt
namespace Perturbed.Chamber
def pairs := (List.finRange 35).flatMap (fun i => (List.finRange 35).filterMap (fun j => if i<j then some (i,j) else none))
def indexTriples := pairs.flatMap (fun (i,j) => (List.finRange 35).filterMap (fun k => if j<k then some (i,j,k) else none))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem chamber_census : pairs.length = 595 ∧ indexTriples.length=6545 ∧
    (indexTriples.filter (fun (i,j,k) => eligible i j k)).length=6405 ∧
    (indexTriples.filter (fun (i,j,k) => !(eligible i j k))).length=140 := by
  decide +kernel
def indexOfLabels (a b c : Fin 7) : Prop := ∃ t : Fin 35, label t 0=a ∧ label t 1=b ∧ label t 2=c
instance (a b c:Fin 7) : Decidable (indexOfLabels a b c) :=
  inferInstanceAs (Decidable (∃ t : Fin 35, label t 0=a ∧ label t 1=b ∧ label t 2=c))
set_option maxRecDepth 15000 in
theorem covers_labels (a b c:Fin 7) : a<b → b<c → indexOfLabels a b c := by
  revert a b c;decide +kernel
theorem sorted_labels (t:Fin 35) : label t 0<label t 1 ∧ label t 1<label t 2 := by
  revert t;decide +kernel
end Perturbed.Chamber
