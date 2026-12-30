import KSFinalLProducts

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def turn (A : QMat) : Packet →ₗ[ℚ] Packet := rev.comp (row A) + row A

theorem fixed_iff (A : QMat) (p : Packet) : fixed A p ↔ turn A p=0 :=
  eq_neg_iff_add_eq_zero

theorem product_entry (P Q : QMat) (a b c e : Ix) :
    product P Q a b c e =
    P a b * Q c e - P a c * Q b e + P a e * Q b c +
    (Q a b * P c e - Q a c * P b e + Q a e * P b c) := by
  simp only [product,halfWedge,Pi.sub_apply,Matrix.add_apply]
  ring

theorem prod_scale (P Q : QMat) (a : ℚ) :
    product (a • P) Q = a • product P Q := by
  funext i j k l
  simp only [product_entry,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem prod_comm (P Q : QMat) : product P Q = product Q P := by
  funext i j k l
  rw [product_entry,product_entry,add_comm]

theorem sym_half (P : QMat) (h : P.transpose = -P) : symmetric (halfWedge P) := by
  unfold symmetric
  funext i j k l
  simp only [rev_val,halfWedge]
  rw [Forms.flip h k i,Forms.flip h l j,Forms.flip h k j,Forms.flip h l i]
  ring

theorem alternating_half (P : QMat) (h : P.transpose = -P) : alternating (halfWedge P) := by
  intro i j k l
  simp only [halfWedge]
  rw [Forms.flip h j i,Forms.flip h k j,Forms.flip h l k,Forms.flip h l j]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem derivative_entry (A P : QMat) (a b : Ix) :
    D₂ A P a b = (∑ u, A a u*P u b) + (∑ u, A b u*P a u) := by
  rw [D₂,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_apply,mul_comm]

theorem derivative_half (A P : QMat) (h : P.transpose = -P) :
    turn A (halfWedge P)= product (D₂ A P) P := by
  funext i j k l
  have hh := sym_half P h
  change row A (halfWedge P) k l i j + row A (halfWedge P) i j k l = _
  have h₁ (u) : halfWedge P u l i j = halfWedge P i j u l :=
    congrArg (fun z : Packet => z i j u l) hh
  have h₂ (u) : halfWedge P k u i j = halfWedge P i j k u :=
    congrArg (fun z : Packet => z i j k u) hh
  rw [row_val,row_val,product_entry]
  simp only [h₁,h₂]
  simp only [derivative_entry,halfWedge,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,add_mul,mul_add]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem fixed_half (A P : QMat) (h : P.transpose = -P) (hz : D₂ A P = 0) :
    fixed A (halfWedge P) := by
  rw [fixed_iff,derivative_half A P h,hz]
  funext i j k l
  simp [product_entry]

end Low
end
end KSFinal
