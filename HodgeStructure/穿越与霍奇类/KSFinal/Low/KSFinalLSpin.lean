import KSFinalLChange

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


namespace Block
variable (U : Block d)


def g (i j : V4) := U.letter i * U.letter j

theorem g_chi (i j : V4) (h : i≠j) : D₂ (U.g i j) actual.χ = 0 := by
  rw [D₂,g,Matrix.transpose_mul,← Matrix.mul_assoc actual.χ,← U.letter_chi,
    Matrix.mul_assoc (U.letter j),← U.letter_chi,← Matrix.mul_assoc (U.letter j),
    U.anti j i h.symm,neg_mul,add_neg_cancel]

theorem d_axis (A : QMat) (ha : D₂ A actual.χ=0) (k : V4) :
    D₂ A (U.blade k) = (A*U.letter k-U.letter k*A)*actual.χ :=
  actual.dPlane ha _

theorem d_first (i j : V4) (h : i≠j) :
    D₂ (U.g i j) (U.blade i) = (-2 * U.w i) • U.blade j := by
  rw [U.d_axis _ (U.g_chi i j h),g,mul_assoc,U.anti j i h.symm,mul_neg,
    ← mul_assoc (U.letter i) (U.letter i),U.square,smul_mul_assoc,one_mul,
    sub_eq_add_neg,← neg_add,← two_smul ℚ,neg_mul,neg_mul,neg_smul,mul_smul,blade,
    smul_mul_assoc,smul_mul_assoc]

theorem d_last (i j : V4) (h : i≠j) :
    D₂ (U.g i j) (U.blade j) = (2 * U.w j) • U.blade i := by
  rw [U.d_axis _ (U.g_chi i j h),g,mul_assoc,U.square,mul_smul_comm,mul_one,
    ← mul_assoc (U.letter j),U.anti j i h.symm,neg_mul,mul_assoc,U.square,
    mul_smul_comm,mul_one,sub_neg_eq_add,← two_smul ℚ,smul_mul_assoc,
    smul_mul_assoc,mul_smul,blade]

theorem d_other (i j k : V4) (h : i≠j) (hi : k≠i) (hj : k≠j) :
    D₂ (U.g i j) (U.blade k) = 0 := by
  rw [U.d_axis _ (U.g_chi i j h),g,mul_assoc,U.anti j k hj.symm,mul_neg,
    ← mul_assoc (U.letter i) (U.letter k),U.anti i k hi.symm,neg_mul,neg_neg,mul_assoc,
    sub_self,zero_mul]

theorem pack_fixed (i j : V4) (h : i≠j) : fixed (U.g i j) U.pack := by
  have hx (k) (hi : k≠i) (hj : k≠j) :
      turn (U.g i j) ((U.w k)⁻¹ • halfWedge (U.blade k))=0 := by
    rw [map_smul,(fixed_iff _ _).mp (fixed_half _ _ (U.skew k)
      (U.d_other i j k h hi hj)),smul_zero]
  rw [fixed_iff,pack,map_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ j⟩),
    Finset.sum_eq_zero (fun k hk =>
      hx k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1),
    add_zero,map_smul,map_smul,derivative_half _ _ (U.skew i),derivative_half _ _ (U.skew j),
    U.d_first _ _ h,U.d_last _ _ h,prod_scale,prod_scale,prod_comm (U.blade j) (U.blade i),
    smul_smul,smul_smul,← add_smul]
  rw [mul_left_comm _ (-2:ℚ),mul_left_comm (U.w j)⁻¹,
    inv_mul_cancel₀ (show U.w i≠0 from U.nz i),inv_mul_cancel₀ (show U.w j≠0 from U.nz j),mul_one,mul_one,neg_add_cancel,zero_smul]

end Block

end Low
end
end KSFinal
