module

public import PairRows.Matrix

/-! Continuity also at h = 0, by the adjugate with determinant one. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial Matrix
noncomputable section

variable {α : Type*} [TopologicalSpace α] {p : α → Base} {Y : α → ℝ[X]}

lemma cont_col (hp : Continuous p) (i : Fin 16) : ContRows (fun z => col (p z) i) := by
  fin_cases i
  · exact cont_fixed 1
  · exact cont_fixed X
  · exact cont_fixed (X^2)
  · exact cont_fixed (X^3)
  · exact cont_fixed (X^4)
  · exact (cont_L hp).mul (cont_fixed X)
  · exact (cont_L hp).mul (cont_fixed (X^2))
  · exact cont_fixed (X^7)
  · exact cont_H hp
  · exact (cont_H hp).mul (cont_fixed X)
  · exact (cont_H hp).mul (cont_fixed (X^2))
  · exact (cont_H hp).mul (cont_fixed (X^3))
  · exact cont_T hp
  · exact (cont_T hp).mul (cont_fixed X)
  · exact (cont_T hp).mul (cont_fixed (X^2))
  exact (cont_H hp).pow 2

theorem inv_adjugate (p : Base) : (matrix p)⁻¹ = (matrix p).adjugate := by
  rw [Matrix.inv_def,matrix_det,Ring.inverse_one,one_smul]

lemma cont_readAll (hp : Continuous p) (hY : ContRows Y) :
    Continuous (fun z => readAll (p z) (Y z)) := by
  have hm : Continuous (fun z => matrix (p z)) :=
    continuous_matrix fun i j => cont_col hp j (exponent i)
  have ho : Continuous (fun z => observe (Y z)) :=
    continuous_pi fun i => hY (exponent i)
  simp only [readAll,inv_adjugate]
  exact hm.matrix_adjugate.matrix_mulVec ho

theorem cont_emit {v : α → Full} (hp : Continuous p) (hv : Continuous v) :
    ContRows (fun z => emit (p z) (v z)) :=
  ContRows.sum (F := fun (i : Fin 16) (z : α) => C (v z i)*col (p z) i) _
    fun i _ => (cont_C ((continuous_apply i).comp hv)).mul (cont_col hp i)

end
end MultiplicationBudget.ABCCommon
