module

public import PairRows.Unique

/-! Forward and inverse continuity on the full independent coordinate space, with no cap needed to read rows. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {α : Type*} [TopologicalSpace α] {p : α → Base} {x : α → MainRows}
    {u : α → Auxiliary}

lemma cont_writeRows (hp : Continuous p) (hx : Continuous x) :
    ContRows (fun z => writeRows (p z) (x z)) := by
  have hz : Continuous (fun _ : α => (0 : Auxiliary)) := continuous_const
  simpa [writeAux] using cont_write hp hx hz

lemma cont_writeAux (hp : Continuous p) (hu : Continuous u) :
    ContRows (fun z => writeAux (p z) (u z)) := by
  have hz : Continuous (fun _ : α => (0 : MainRows)) := continuous_const
  simpa [writeRows,remainderRows,basisRows] using cont_write hp hz hu

def restoreEquiv (p : Base) :
    (MainRows × Auxiliary) ≃ {Y : ℝ[X] // Y.natDegree ≤ 16 ∧ Y.coeff 15 = 0} where
  toFun v := ⟨_,realized_range p v.1 v.2⟩
  invFun y := (restoreRows p y.val,residualAux p y.val)
  left_inv v := Prod.ext (restore_both p v.1 v.2).1 (restore_both p v.1 v.2).2
  right_inv y := Subtype.ext (restore_exact p y.property.1 y.property.2)

theorem principal_unique (p : Base) {Y Z : ℝ[X]} (hY : Y.natDegree ≤ 16)
    (hY' : Y.coeff 15 = 0) (hZ : Z.natDegree ≤ 16) (hZ' : Z.coeff 15 = 0) :
    restoreRows p Y = restoreRows p Z ↔ Y-Z ∈ V p := by
  rw [restore_iff hY hY']
  have hz := restore_mod p hZ hZ'
  constructor
  · intro h
    simpa using (V p).sub_mem h hz
  intro h
  simpa using (V p).add_mem h hz

end
end MultiplicationBudget.ABCCommon
