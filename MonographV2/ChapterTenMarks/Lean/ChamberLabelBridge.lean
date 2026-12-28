import ChamberFiberCount
import GivenGerms
import SliceCharts
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Chamber Filter Topology Finset
open ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
set_option maxRecDepth 30000
theorem tripleLabel_cover (t : Finset (Fin 7)) (ht : t.card=3) :
    ∃ i : Fin 35, labels3 i=t := by
  revert t
  decide +kernel
theorem tripleLabel_inj : Function.Injective labels3 := by
  intro i j
  revert i j
  decide +kernel
set_option maxHeartbeats 10000000 in
theorem eligible_union (a b c : Fin 35) (ab : a<b) (bc : b<c) :
    eligible a b c ↔ 5 ≤ (labels3 a ∪ labels3 b ∪ labels3 c).card := by
  revert a b c
  decide +kernel

theorem wall_unordered (H : Fin 35 → Slice3 → ℝ) (x : Slice3)
    (h : ∀ a b c:Fin 35, a<b → b<c → eligible a b c →
      (H a x=0 ∧ H b x=0 ∧ H c x=0 ↔ x=0))
    (hx : x≠0)
    (a b c : Fin 35) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : H a x=0) (hb : H b x=0) (hc : H c x=0) :
    (labels3 a∪labels3 b∪labels3 c).card≤4 := by
  by_contra! he
  have he5 : 5 ≤ (labels3 a∪labels3 b∪labels3 c).card := by omega
  rcases lt_or_gt_of_ne hab with ab|ba
  · rcases lt_or_gt_of_ne hbc with bc|cb
    · exact hx ((h a b c ab bc ((eligible_union a b c ab bc).mpr he5)).mp ⟨ha,hb,hc⟩)
    · rcases lt_or_gt_of_ne hac with ac|ca
      · exact hx ((h a c b ac cb ((eligible_union a c b ac cb).mpr (by simpa [union_comm,union_left_comm,union_assoc] using he5))).mp ⟨ha,hc,hb⟩)
      · exact hx ((h c a b ca ab ((eligible_union c a b ca ab).mpr (by simpa [union_comm,union_left_comm,union_assoc] using he5))).mp ⟨hc,ha,hb⟩)
  · rcases lt_or_gt_of_ne hac with ac|ca
    · exact hx ((h b a c ba ac ((eligible_union b a c ba ac).mpr (by simpa [union_comm,union_left_comm,union_assoc] using he5))).mp ⟨hb,ha,hc⟩)
    · rcases lt_or_gt_of_ne hbc with bc|cb
      · exact hx ((h b c a bc ca ((eligible_union b c a bc ca).mpr (by simpa [union_comm,union_left_comm,union_assoc] using he5))).mp ⟨hb,hc,ha⟩)
      · exact hx ((h c b a cb ba ((eligible_union c b a cb ba).mpr (by simpa [union_comm,union_left_comm,union_assoc] using he5))).mp ⟨hc,hb,ha⟩)
#print axioms tripleLabel_cover
#print axioms eligible_union
#print axioms wall_unordered
end
end Chapter10.WeakJacobian.Paper.Pert
