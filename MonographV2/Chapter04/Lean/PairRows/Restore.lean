module

public import PairRows.Order
public import PairRows.Reconstruction

/-! The complete row decomposition (5) with all old coordinates retained, and both inverse identities. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

set_option maxHeartbeats 600000 in
theorem emit_arrange (p : Base) (x : MainRows) (u : Auxiliary) :
    emit p (arrange x u) = writeRows p x + writeAux p u := by
  simp [emit,Fin.sum_univ_succ,arrange,col,writeRows,writeAux,remainderRows,basisRows]
  ring

theorem restore_both (p : Base) (x : MainRows) (u : Auxiliary) :
    restoreRows p (writeRows p x + writeAux p u) = x ∧
      residualAux p (writeRows p x + writeAux p u) = u := by
  rw [restoreRows,residualAux,←emit_arrange,read_emit]
  exact arrange_left x u

theorem restore_exact (p : Base) {Y : ℝ[X]} (hy : Y.natDegree ≤ 16) (hs : Y.coeff 15 = 0) :
    writeRows p (restoreRows p Y) + writeAux p (residualAux p Y) = Y := by
  rw [restoreRows,residualAux,←emit_arrange,arrange_right,emit_read p hy hs]

theorem old_mem (p : Base) (u : Auxiliary) : writeAux p u ∈ V p :=
  (V p).add_mem ((V p).add_mem ((V p).add_mem ((V p).add_mem ((V p).add_mem
    (cMul _ (T_mem p)) (cMul _ (U_le_V p (H_mem p)))) (cMul _ (E_le_V p x4E)))
    (cMul _ (E_le_V p x2E))) (cMul _ (E_le_V p xE))) (const_mem (E_le_V p oneE) _)

theorem restore_mod (p : Base) {Y : ℝ[X]} (hy : Y.natDegree ≤ 16) (hs : Y.coeff 15 = 0) :
    Y-writeRows p (restoreRows p Y) ∈ V p := by
  rw [sub_eq_iff_eq_add'.mpr (restore_exact p hy hs).symm]
  exact old_mem _ _

end
end MultiplicationBudget.ABCCommon
