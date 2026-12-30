import KSFinalLParity

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



variable {p : Packet} {L A : QMat} {δ : ℚ}

def double (L : QMat) (p : Packet) := row L (row L p)

theorem slice_vanish (hs : symmetric p) (hl : fixed L p)
    (hL : L*L=δ • (1:QMat)) (hδ : δ≠0)
    (ha : fixed A p) (hb : fixed (A*L) p) (h : A*L=L*A) :
    row A (double L p) = 0 := by
  have hc : symmetric (double L p) := even_of_two hs hl hl rfl
  have hcl : fixed L (double L p) := odd_of_three hs hl hl rfl
  have hca : fixed A (double L p) := odd_of_three hs hl ha h
  have hcb : fixed (A*L) (double L p) := by
    apply odd_of_three hs hl hb
    rw [← mul_assoc L A L,h]
  have he := even_of_two hc hca hcl h
  have eq : row A (row L (double L p)) = (2:ℚ) • row (A*L) (double L p) := by
    rw [row_comm _ h]
    apply ext_slab
    intro k l
    simp only [slab_row,map_smul,double]
    exact twice A L _ h (pair_image hL _)
  have ho : fixed A (row L (double L p)) := by
    unfold fixed
    rw [eq,map_smul,show rev (row (A*L) (double L p)) = -row (A*L) (double L p) from hcb,
      smul_neg]
  have h0 : row A (row L (double L p)) = 0 := by
    have ht := (show rev (row A (row L (double L p))) =
      row A (row L (double L p)) from he).symm.trans ho
    have h₀ : (2:ℚ) • row A (row L (double L p)) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp ht
    exact (smul_eq_zero.mp h₀).resolve_left (by norm_num : (2:ℚ)≠0)
  rw [double,cube_row hL,map_smul] at h0
  have hh := (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hδ)
  rw [double,row_comm _ h,hh,map_zero]

theorem skew_D₂ (A B : QMat) (hb : B.transpose= -B) : (D₂ A B).transpose= -D₂ A B := by
  rw [D₂,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,hb,neg_mul,mul_neg,neg_add,add_comm]

theorem skew_slab (ha : alternating p) (k l : Ix) :
    (slab k l p).transpose = -slab k l p := by
  ext i j
  exact (ha i j k l).1

theorem skew_double (L : QMat) (ha : alternating p) (k l : Ix) :
    (slab k l (double L p)).transpose = -slab k l (double L p) :=
  skew_D₂ _ _ (skew_D₂ _ _ (skew_slab ha k l))

theorem double_symmetric (hs : symmetric p) (hl : fixed L p) :
    symmetric (double L p) := even_of_two hs hl hl rfl

end Low
end
end KSFinal
