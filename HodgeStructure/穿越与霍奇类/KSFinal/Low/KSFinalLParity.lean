import KSFinalLSlices

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem even_of_two {p : Packet} (hs : symmetric p) {A B : QMat} (ha : fixed A p)
    (hb : fixed B p) (h : A*B=B*A) : symmetric (row A (row B p)) := by
  have ht := row_swap p A B
  rw [show rev p = p from hs,show rev (row A p) = -row A p from ha,
    show rev (row B p) = -row B p from hb,map_neg,map_neg,map_neg,neg_inj,
    ← row_comm p h] at ht
  exact ht.symm

theorem odd_of_three {p : Packet} (hs : symmetric p) {L A : QMat} (hl : fixed L p)
    (ha : fixed A p) (h : A*L=L*A) : fixed A (row L (row L p)) := by
  have hh := even_of_two hs hl hl rfl
  have ht := even_of_two hs ha hl h
  have hr := row_swap (row L p) A L
  rw [show rev (row L p) = -row L p from hl,map_neg,map_neg,
    show rev (row L (row L p)) = row L (row L p) from hh,
    show rev (row A (row L p)) = row A (row L p) from ht,
    map_neg,map_neg,← row_comm (row L p) h] at hr
  exact neg_eq_iff_eq_neg.mp hr.symm

theorem twice (A L X : QMat) (h : A*L=L*A) (hx : L*X=X*L.transpose) :
    D₂ L (D₂ A X) = (2:ℚ) • D₂ (A*L) X := by
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at ht
  rw [D₂,D₂,D₂,Matrix.transpose_mul,two_smul]
  have h1 : L*(A*X)=A*L*X := by rw [← mul_assoc,h]
  have h2 : L*(X*A.transpose) = X*(L.transpose * A.transpose) := by
    rw [← mul_assoc,hx,mul_assoc]
  have h3 : A*X*L.transpose=A*L*X := by rw [mul_assoc,← hx,mul_assoc]
  have h4 : X*A.transpose*L.transpose=X*(L.transpose*A.transpose) := by
    rw [mul_assoc,ht]
  rw [mul_add,add_mul,h1,h2,h3,h4]

theorem pair_image {L : QMat} {δ : ℚ} (hL : L*L=δ • (1:QMat)) (X : QMat) :
    L*(D₂ L X)=(D₂ L X)*L.transpose := by
  have ht := congrArg Matrix.transpose hL
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at ht
  rw [D₂,mul_add,add_mul,← mul_assoc,hL,smul_mul_assoc,one_mul,
    mul_assoc X L.transpose L.transpose,ht,mul_smul_comm,mul_one,
    mul_assoc,add_comm]

theorem square_pair {L : QMat} {δ : ℚ} (hL : L*L=δ • (1:QMat)) (X : QMat) :
    D₂ L (D₂ L X) = (2:ℚ) • (δ • X + L*X*L.transpose) := by
  rw [D₂,pair_image hL X,← two_smul ℚ,D₂,add_mul,mul_assoc X]
  have ht := congrArg Matrix.transpose hL
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at ht
  rw [ht,mul_smul_comm,mul_one,add_comm]

theorem cube_pair {L : QMat} {δ : ℚ} (hL : L*L=δ • (1:QMat)) (X : QMat) :
    D₂ L (D₂ L (D₂ L X)) = (4*δ) • D₂ L X := by
  rw [square_pair hL,pair_image hL X]
  have ht := congrArg Matrix.transpose hL
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at ht
  rw [mul_assoc,ht,mul_smul_comm,mul_one,← two_smul ℚ]
  module

theorem cube_row {L : QMat} {δ : ℚ} (hL : L*L=δ • (1:QMat)) (p : Packet) :
    row L (row L (row L p)) = (4*δ) • row L p := by
  apply ext_slab
  intro k l
  simp only [slab_row,map_smul,cube_pair hL]

end Low
end
end KSFinal
