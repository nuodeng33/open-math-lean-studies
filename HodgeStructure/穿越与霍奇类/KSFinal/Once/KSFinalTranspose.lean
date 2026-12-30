import KSFinalUniform

namespace KSFinal
noncomputable section
namespace Forms
open KSClifford
variable {K N : Type*} [Field K] [Fintype N] [DecidableEq N] [Invertible (2:K)]
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

omit [Fintype N] [DecidableEq N] [Invertible (2:K)] in
theorem skew_half (P : Square K N) (hp : P.transpose = -P) (a b i j : N) :
    halfWedge P b a i j = -halfWedge P a b i j := by
  rw [halfWedge,halfWedge,flip hp b a]
  ring

omit [DecidableEq N] [Invertible (2:K)] in
theorem skew_con (ω : Fourth K N) (hw : ∀ a b i j, ω b a i j = -ω a b i j) (Y : Square K N) :
    (contraction ω Y).transpose = -(contraction ω Y) := by
  ext a b
  simp only [Matrix.transpose_apply,Matrix.neg_apply,contraction,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.of_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hw a b i j,neg_mul]

include hc

theorem mask_transpose (x : Square K N) :
    ((adjoint C hc).mask x.transpose).transpose =
    (2:K)⁻¹ • part C.val (C⁻¹).val x := by
  rw [Adjoint.mask_val,invOf_eq_inv,Matrix.transpose_smul,Matrix.transpose_add,
      Matrix.transpose_transpose,adjoint_val,Matrix.transpose_transpose,Matrix.transpose_mul,
      hc,neg_mul,← sub_eq_add_neg]
  rfl

theorem measure_transpose (ω : Fourth K N) (hw : ∀ a b i j, ω b a i j = -ω a b i j)
    (x : Square K N) :
    (measure C hc ω x.transpose).transpose =
      KSClifford.observe ω (C⁻¹).val ((2:K)⁻¹ • part C.val (C⁻¹).val x) := by
  let y := (adjoint C hc).mask x.transpose
  have hy : (C⁻¹).val * y.transpose = y * (C⁻¹).val := by
    have h := skew_input C hc y ((adjoint C hc).mask_image _)
    rw [Matrix.transpose_mul,inv_skew C hc,neg_mul,neg_inj] at h
    exact h
  rw [measure_val,Matrix.transpose_neg,Matrix.transpose_mul,skew_con _ hw,inv_skew C hc,
    neg_mul_neg,← mask_transpose C hc,← neg_mul]
  change _ = -con ω ((C⁻¹).val * y.transpose) * (C⁻¹).val
  rw [hy]
  rfl

omit hc [Invertible (2:K)] in
theorem line_transpose (e : Square K N) (d : K) (x : Square K N) :
    (lineMask e.transpose d x).transpose = lineMask e d x.transpose := by
  rw [lineMask_val,lineMask_val,Matrix.transpose_smul,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,mul_assoc]

end Forms

end
end KSFinal
