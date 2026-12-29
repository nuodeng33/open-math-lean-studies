import ShellCheckC

namespace RootShell
open Finset

theorem everyAxis : ∀ a, batch a = true := by
  intro a
  fin_cases a
  · exact batchA
  · exact batchB
  · exact batchC

theorem balance (i : Slot) (a : Axis) (u v : Coord) : matchAt i a u v := by
  have t := List.all_eq_true.mp (everyAxis a) i (List.mem_finRange _)
  have t' := List.all_eq_true.mp t u (List.mem_finRange _)
  have h := List.all_eq_true.mp t' v (List.mem_finRange _)
  let _ : Decidable (matchAt i a u v) := by unfold matchAt; infer_instance
  exact of_decide_eq_true h

theorem physical (x : V → ℤ)
    (h : ∀ i j, coeff (embed i) (embed j) ≠ 0 → x i ≤ x j) (hn : ∃ i, x i ≠ x 0) :
    0 < ∑ i, (w8 (label i) * (axisTrace (projector (label i)) 0 +
        axisTrace (projector (label i)) 1 + axisTrace (projector (label i)) 2)) * x i := by
  have ht := mul_neg_of_pos_of_neg (show (0:ℤ)<4 by decide) (forAllCuts x h hn)
  apply neg_neg_iff_pos.mp
  rw [mul_sum] at ht
  refine lt_of_eq_of_lt ?_ ht
  rw [← sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [exactTilt, (coreMatch i).1]
  ring

set_option maxRecDepth 5200
set_option maxHeartbeats 3500000

theorem incidenceCheck :
    (List.finRange 48).all (fun i => (adj i).all (fun j =>
        typeEdges.contains (i,j) || typeEdges.contains (j,i))) = true ∧
    typeEdges.all (fun e => (adj e.1).contains e.2 && (adj e.2).contains e.1) = true := by
  decide +kernel

theorem noRepeat : (List.finRange 48).all (fun i =>
    decide ((adj i).dedup.length = (adj i).length)) = true := by decide +kernel

end RootShell
