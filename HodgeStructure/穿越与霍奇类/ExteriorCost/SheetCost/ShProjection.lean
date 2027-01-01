import ShForm
import Mathlib.Algebra.Module.BigOperators

noncomputable section
open Finset Classical
namespace Sheet

variable {I V : Type} [AddCommGroup V] [Module ℚ V] (s : Family I V)

theorem err_root (i j : I) : s.pair (err s i) (s.root j) =
    s.d*s.e*(if i=j then 2 else 0) - 2*s.e - s.d*gram s i j := by
  have rq : s.pair s.eta (s.root j) = 2 := (s.sym _ _).trans (s.rq j)
  have rt : s.pair (s.pull i) (s.root j) = gram s i j :=
    (s.sym _ _).trans (gram_symm s j i)
  simp only [err,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,s.rr,rq,rt]
  ring

theorem err_err (i j : I) : s.pair (err s i) (err s j) =
    s.d*s.e*(s.d*s.e*(if i=j then 2 else 0) - 2*s.e - s.d*gram s i j) := by
  conv_lhs => rhs; unfold err
  rw [map_sub,map_sub,map_smul,map_smul,map_smul,
     err_root,err_q,err_t]
  simp

variable [Fintype I]
def roots (c : I → ℚ) : V := ∑ i, c i • s.root i
def loss (c : I → ℚ) : V := ∑ i, c i • err s i

theorem loss_form (c : I → ℚ) :
    loss s c =
      (s.d*s.e) • roots s c - (∑ i, c i) • s.e • s.eta -
      s.d • (∑ i, c i • s.pull i) := by
  simp only [loss,err,smul_sub,roots,sum_sub_distrib,smul_sum,sum_smul]
  simp only [smul_comm (c _) (s.d*s.e),smul_comm (c _) s.d]

theorem loss_sign (c : I → ℚ) (hc : roots s c ∈ s.hod) :
    0 ≤ s.pair (loss s c) (loss s c) ∧
      (s.pair (loss s c) (loss s c) = 0 → loss s c = 0) := by
  apply s.sign
  · rw [loss_form]
    refine s.hod.sub_mem (s.hod.sub_mem (s.hod.smul_mem _ hc)
      (s.hod.smul_mem _ (s.hod.smul_mem _ s.qh))) (s.hod.smul_mem _ ?_)
    exact s.hod.sum_mem (fun i _ => s.hod.smul_mem _ (s.th i))
  · simp only [loss,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      err_q,smul_zero,sum_const_zero]
  · intro i
    simp only [loss,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      err_t,smul_zero,sum_const_zero]
  · intro w hw
    simp only [loss,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      err_more s _ hw,smul_zero,sum_const_zero]

end Sheet
