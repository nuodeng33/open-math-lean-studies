import KSFinalCrAlt

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


def kernel : Op N →ₗ[ℚ] Four N where
  toFun f i j k l := (C.val*f (Matrix.single l k 1*C.val)) i j
  map_add' f g := by
    funext i j k l
    simp only [LinearMap.add_apply,mul_add,Matrix.add_apply,Pi.add_apply]
  map_smul' t f := by
    funext i j k l
    simp only [LinearMap.smul_apply,mul_smul_comm,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

theorem kernel_val (f : Op N) (i j k l : N) :
    kernel C f i j k l = (C.val*f (Matrix.single l k 1*C.val)) i j := rfl

def unpack : Op N →ₗ[ℚ] Four N := (24:ℚ)⁻¹ • (alt.comp (kernel C))

theorem unpack_val (f : Op N) :
    unpack C f = (24:ℚ)⁻¹ • alt (kernel C f) := rfl

theorem sand_entry (a b : Mat N) (i j k l : N) :
    (a * Matrix.single l k (1:ℚ) * b) i j = a i l * b k j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro z _ hz
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz,zero_mul]),
    Matrix.mul_single_apply_same,mul_one]

theorem kernel_sandwich (a b : Mat N) :
    kernel C (sandwich a b) = switch₁ (C.val*a) (C.val*b) := by
  funext i j k l
  rw [kernel_val,sand_val,switch₁,← sand_entry]
  simp only [mul_assoc]

theorem kernel_collapse (a b : Mat N) :
    kernel C (collapse a b) = simple (C.val*b) (C.val*a) := by
  funext i j k l
  rw [kernel_val,collapsed,mul_smul_comm,Matrix.smul_apply,smul_eq_mul,
    Matrix.trace_mul_comm,mul_assoc,Matrix.trace_single_mul,one_smul,mul_comm]
  rfl

theorem flip_single (k l : N) :
    (adjoint C hc).ρ (Matrix.single l k 1*C.val) = -(Matrix.single k l 1*C.val) := by
  rw [adjoint_val,Matrix.transpose_mul,hc,Matrix.transpose_single,neg_mul,mul_neg,
    Units.inv_mul_cancel_left,neg_mul]

theorem kernel_reverse (a b : Mat N) :
    kernel C (sandwich a b * (adjoint C hc).ρ) = switch₂ (C.val*a) (C.val*b) := by
  funext i j k l
  rw [kernel_val,mul_apply_eq_comp,flip_single,map_neg,mul_neg,Matrix.neg_apply]
  exact congrArg Neg.neg (congrArg (fun p : Four N => p i j l k) (kernel_sandwich C a b))

theorem contracted_single (ω : Four N) (i j k l : N) :
    contraction ω (Matrix.single l k 1) i j = ω i j l k := by
  simp [contraction,Matrix.single_apply,ite_and,mul_ite]

theorem mask_single (k l : N) :
    (adjoint C hc).mask (Matrix.single l k 1*C.val)*(C⁻¹).val =
    (2:ℚ)⁻¹ • (Matrix.single l k 1-Matrix.single k l 1) := by
  rw [Adjoint.mask_val,invOf_eq_inv,flip_single,smul_mul_assoc,← sub_eq_add_neg,
    ← sub_mul,mul_assoc,Units.mul_inv,mul_one]

theorem kernel_read {p : Four N} (ha : Alt p) : kernel C (measure C hc p) = p := by
  funext i j k l
  rw [kernel_val,measure_val,mask_single,mul_neg,Units.mul_inv_cancel_left,map_smul,
    map_sub,Matrix.neg_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    contracted_single,contracted_single,ha.last i j k l]
  ring

theorem retraction {p : Four N} (ha : Alt p) : unpack C (measure C hc p) = p := by
  rw [unpack_val,kernel_read C hc ha,ha.value,inv_smul_smul₀ (by norm_num : (24:ℚ)≠0)]

end Criterion
end
end KSFinal
