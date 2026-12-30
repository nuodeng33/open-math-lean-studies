import KSFinalYLayer

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


theorem trace_kernel (M : Op N) (i j k l : N) :
    (basisAt C i j * M (basisAt C k l)).trace = kernel C M i j k l := by
  rw [basisAt,mul_assoc,Matrix.trace_single_mul,one_smul]
  rfl

theorem symmetric_test (p : Four N) (hp : Alt p) (X Y : Mat N) :
    (X * measure C hc p Y).trace = (Y * measure C hc p X).trace := by
  have hh (i j k l : N) :
      (basisAt C i j * measure C hc p (basisAt C k l)).trace =
      (basisAt C k l * measure C hc p (basisAt C i j)).trace := by
    rw [trace_kernel,trace_kernel,kernel_read C hc hp,hp.flip]
  have hm (i j : N) : (basisAt C i j * measure C hc p Y).trace =
      (Y * measure C hc p (basisAt C i j)).trace := by
    rw [← recombine C Y]
    simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,
      mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => congrArg (_ • ·) (hh i j k l)
  rw [← recombine C X]
  simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,
    mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,hm]

theorem adj_post (M : Op N) (i j k l : N) :
    kernel C ((adjoint C hc).ρ*M) i j k l = -kernel C M j i k l := by
  rw [kernel_val,mul_apply_eq_comp,adjoint_val,← mul_assoc,Units.mul_inv_cancel_left]
  let X := M (Matrix.single l k 1*C.val)
  change (X.transpose*C.val) i j = -(C.val*X) j i
  have ht : X.transpose*C.val = -(C.val*X).transpose := by
    rw [Matrix.transpose_mul,hc,mul_neg,neg_neg]
  rw [ht,Matrix.neg_apply,Matrix.transpose_apply]

theorem adj_pre (M : Op N) (i j k l : N) :
    kernel C (M*(adjoint C hc).ρ) i j k l = -kernel C M i j l k := by
  rw [kernel_val,mul_apply_eq_comp,flip_single,map_neg,mul_neg,Matrix.neg_apply]
  rfl

theorem post_fixed (p : Four N) (hp : Alt p) :
    (adjoint C hc).ρ * measure C hc p = measure C hc p := by
  apply ker_inj C
  funext i j k l
  rw [adj_post C hc,kernel_read C hc hp,hp.first i j k l,neg_neg]

theorem pre_fixed (p : Four N) (hp : Alt p) :
    measure C hc p * (adjoint C hc).ρ = measure C hc p := by
  apply ker_inj C
  funext i j k l
  rw [adj_pre C hc,kernel_read C hc hp,hp.last i j k l,neg_neg]

theorem sand_flip (a b : Mat N) :
    sandwich a b*(adjoint C hc).ρ =
      (adjoint C hc).ρ*sandwich ((adjoint C hc).ρ b) ((adjoint C hc).ρ a) := by
  apply LinearMap.ext
  intro X
  let J := adjoint C hc
  change a*J.ρ X*b=J.ρ (J.ρ b*X*J.ρ a)
  rw [J.reverse,J.reverse,J.involutive,J.involutive,mul_assoc]

end Layer
end
end KSFinal
