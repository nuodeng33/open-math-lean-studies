import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Box (i : Type) := Matrix i i ℚ

omit [DecidableEq ι] in
theorem pair_trace {x y : Box ι} (hx : xᵀ = x) (hy : yᵀ = -y) :
    trace (x*y) = 0 := by
  have h : trace (x*y) = -trace (x*y) := by
    calc
      _ = trace ((x*y)ᵀ) := (trace_transpose _).symm
      _ = _ := by rw [transpose_mul,hx,hy,neg_mul,trace_neg,trace_mul_comm y x]
  linarith

omit [DecidableEq ι] in
theorem square_zero {x : Box ι} (hx : trace (xᵀ*x) = 0) : x = 0 := by
  by_contra he
  have hh : ¬∀ i j, x i j = 0 := fun e => he (Matrix.ext e)
  obtain ⟨i,hi⟩ := not_forall.mp hh
  obtain ⟨j,hij⟩ := not_forall.mp hi
  apply (ne_of_gt _ : trace (xᵀ*x) ≠ 0) hx
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  refine ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ?_⟩
  exact ⟨i,Finset.mem_univ _,mul_self_pos.mpr hij⟩

omit [DecidableEq ι] in
theorem self_left (x : Box ι) {d : Box ι} (hd : dᵀ = -d) : trace (xᵀ*(d*x)) = 0 := by
  rw [←mul_assoc,trace_mul_comm,←mul_assoc]
  exact pair_trace (by simp) hd

omit [DecidableEq ι] in
theorem self_right (x : Box ι) {d : Box ι} (hd : dᵀ = -d) : trace (xᵀ*(x*d)) = 0 := by
  rw [←mul_assoc]
  exact pair_trace (by simp) hd

end
end FieldShape
