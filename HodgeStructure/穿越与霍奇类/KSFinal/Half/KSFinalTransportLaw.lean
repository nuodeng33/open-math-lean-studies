import KSFinalNonlinear

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem D_adj : (adjoint χ skew).ρ D = -D := by
  rw [D,south,north,Adjoint.reverse,table_self,table_self]
  exact polar_anti

theorem D_crossing (i : Axis) (ha : i ≠ 0) (hb : i ≠ 1) :
    D * table.E i = table.E i * D := by
  rw [D,south,north,mul_assoc,table.anti 0 i ha.symm,mul_neg,← mul_assoc,
    table.anti 1 i hb.symm,neg_mul,neg_neg,mul_assoc]

theorem D_central (z : QMat) (hz : z ∈ multiplicity) : D*z=z*D := by
  rw [D,mul_assoc,north,south,(input_of_axis 0).central z hz,← mul_assoc,(input_of_axis 1).central z hz,mul_assoc]

theorem boost_adj (t : ℚ) (ht : t ≠ 0) :
    (adjoint χ skew).ρ (boost t) = t • boost t⁻¹ := by
  have h1 : (adjoint χ skew).ρ 1 = 1 := by
    rw [adjoint_val,Matrix.transpose_one,mul_one,Units.inv_mul]
  rw [boost,boost,map_add,map_smul,map_smul,D_adj,h1,smul_neg,smul_add,smul_smul,smul_smul,
    ← neg_smul]
  congr 2 <;> field_simp <;> ring

variable (t : ℚ) (ht : t ≠ 0)
include ht

theorem transport_mul (x y : QMat) :
    transport t (x*y) = transport t x * transport t y := by
  rw [transport_val,transport_val,transport_val]
  have hi : boost t⁻¹ * boost t = 1 := by
    rw [boost_comp,inv_mul_cancel₀ ht]
    norm_num [boost]
  simp only [mul_assoc]
  rw [← mul_assoc (boost t⁻¹) (boost t),hi,one_mul]

theorem transport_trace (x : QMat) :
    tr ℚ KSFull.C (transport t x) = tr ℚ KSFull.C x := by
  change (transport t x).trace = x.trace
  rw [transport_val,Matrix.trace_mul_comm,← mul_assoc,boost_comp,inv_mul_cancel₀ ht]
  norm_num [boost]

theorem transport_fixed (z : QMat) (hz : D*z=z*D) : transport t z = z := by
  have h : boost t*z=z*boost t := by
    rw [boost,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
        mul_smul_comm,one_mul,mul_one,hz]
  rw [transport_val,h,mul_assoc,boost_inv _ ht,mul_one]

theorem transport_dual (x : QMat) :
    (adjoint χ skew).ρ (transport t x) = transport t ((adjoint χ skew).ρ x) := by
  rw [transport_val,transport_val,Adjoint.reverse,Adjoint.reverse,boost_adj _ ht,
    boost_adj _ (inv_ne_zero ht),inv_inv,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,mul_assoc,smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem transport_H (x : QMat) :
    (adjoint χ skew).mask (transport t x) = transport t ((adjoint χ skew).mask x) := by
  rw [Adjoint.mask_val,Adjoint.mask_val,transport_dual _ ht,map_smul,map_add]

end Actual

end
end KSFinal
