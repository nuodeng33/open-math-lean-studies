import KSFinalCrQuotient

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


def basisAt (i j : N) : Mat N := Matrix.single j i 1 * C.val

theorem recombine (X : Mat N) :
    ∑ i, ∑ j, (X*(C⁻¹).val) j i • basisAt C i j = X := by
  have h : ∑ i, ∑ j, (X*(C⁻¹).val) j i • Matrix.single j i 1 = X*(C⁻¹).val := by
    ext a b
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul,
      mul_ite,mul_one,mul_zero,ite_and]
    simp
  simp only [basisAt,← smul_mul_assoc,← Finset.sum_mul]
  rw [h,mul_assoc,Units.inv_mul,mul_one]

theorem ker_inj : Function.Injective (kernel C) := by
  intro A B h
  have hh (i j) : A (basisAt C i j) = B (basisAt C i j) := by
    apply C.isUnit.mul_left_cancel
    ext a b
    exact congrArg (fun z : Four N => z a b i j) h
  apply LinearMap.ext
  intro X
  conv_lhs => rw [← recombine C X]
  conv_rhs => rw [← recombine C X]
  simp only [map_sum,map_smul,hh]

theorem unit_coeff (a b : Mat N) (i j : N) :
    sandwich a b (basisAt C i j) * (C⁻¹).val =
      a * Matrix.single j i 1 * ((adjoint C hc).ρ b).transpose := by
  have hr : ((adjoint C hc).ρ b).transpose = C.val*b*(C⁻¹).val := by
    rw [adjoint_val,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      inv_skew C hc,hc,neg_mul,mul_neg,mul_neg,neg_neg,mul_assoc]
  rw [hr,sand_val,basisAt]
  simp only [mul_assoc]

theorem pre_sand (M : Op N) (a b : Mat N) (i j k l : N) :
    kernel C (M*sandwich a b) i j k l =
      ∑ x, ∑ y, ((adjoint C hc).ρ b) x k * a y l * kernel C M i j x y := by
  rw [kernel_val,mul_apply_eq_comp]
  change (C.val * M (sandwich a b (basisAt C k l))) i j = _
  rw [← recombine C (sandwich a b (basisAt C k l)),unit_coeff C hc]
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,sand_entry,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (a y l)]
  rfl

theorem post_sand (M : Op N) (a b : Mat N) (i j k l : N) :
    kernel C (sandwich a b*M) i j k l =
      ∑ x, ∑ y, ((adjoint C hc).ρ a) x i * b y j * kernel C M x y k l := by
  have hr : ((adjoint C hc).ρ a).transpose * C.val = C.val * a := by
    rw [adjoint_val,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      inv_skew C hc,hc,neg_mul,mul_neg,mul_neg,neg_neg,mul_assoc,mul_assoc,Units.inv_mul,mul_one]
  rw [kernel_val,mul_apply_eq_comp,sand_val]
  let V := M (basisAt C k l)
  have ht : C.val*(a*V*b) = ((adjoint C hc).ρ a).transpose * (C.val*V*b) := by
    simp only [← mul_assoc,hr]
  change (C.val*(a*V*b)) i j = _
  rw [ht,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.transpose_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm _ (b y j),← mul_assoc]
  rfl

def slots (a b c d : Mat N) (p : Four N) : Four N := fun i j k l =>
  ∑ x, ∑ y, a x i * b y j * (∑ u, ∑ v, c u k * d v l * p x y u v)

theorem all_slots (M : Op N) (a b c d : Mat N) :
    kernel C (sandwich a b * (M * sandwich c d)) =
    slots ((adjoint C hc).ρ a) b ((adjoint C hc).ρ d) c (kernel C M) := by
  funext i j k l
  simp only [post_sand C hc,pre_sand C hc,slots]

end Layer
end
end KSFinal
