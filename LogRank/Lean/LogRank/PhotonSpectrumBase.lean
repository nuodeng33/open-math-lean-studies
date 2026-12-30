module

public import LogRank.StatePickView

/-! Paired eigenvalues on a common finite probability space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix Real StatePick BinaryGrowth
open scoped Classical

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ}
variable (V : View A) (W : View B)

def changeBasis : Matrix I I ℝ := V.Oᵀ * W.O

def lhs (z : I × I) : ℝ := V.d z.1 * (changeBasis V W z.1 z.2)^2

def rhs (z : I × I) : ℝ := W.d z.2 * (changeBasis V W z.1 z.2)^2

def logOp : Matrix I I ℝ := rebuild W.O (fun i => log (W.d i))

theorem lhs_nn (z : I × I) : 0 ≤ lhs V W z := mul_nonneg (V.nn _) (sq_nonneg _)

theorem rhs_nn (z : I × I) : 0 ≤ rhs V W z := mul_nonneg (W.nn _) (sq_nonneg _)

theorem change_transpose : (changeBasis V W)ᵀ = changeBasis W V := by
  rw [changeBasis, transpose_mul, transpose_transpose, changeBasis]

theorem change_left : changeBasis V W * (changeBasis V W)ᵀ = 1 := by
  rw [change_transpose, changeBasis, changeBasis, ← Matrix.mul_assoc, Matrix.mul_assoc V.Oᵀ,
    W.left, Matrix.mul_one, V.right]

theorem change_total (i : I) : ∑ j, (changeBasis V W i j)^2 = 1 := by
  have h := congrArg (fun M : Matrix I I ℝ => M i i) (change_left V W)
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, sq] using h

theorem lhs_total (i : I) : ∑ j, lhs V W (i,j) = V.d i := by
  simp only [lhs, ← Finset.mul_sum, change_total, mul_one]

theorem rhs_total (j : I) : ∑ i, rhs V W (i,j) = W.d j := by
  have h (i : I) : rhs V W (i,j) = lhs W V (j,i) := by
    simp only [rhs, lhs, ← change_transpose V W, transpose_apply]
  simp only [h, lhs_total]

theorem sum_lhs : ∑ z, lhs V W z = A.trace := by
  rw [Fintype.sum_prod_type]
  simp only [lhs_total, V.sum_d]

theorem sum_rhs : ∑ z, rhs V W z = B.trace := by
  rw [Fintype.sum_prod_type_right]
  simp only [rhs_total, W.sum_d]

theorem in_basis : W.Oᵀ * B * W.O = diagonal W.d := by
  conv => lhs; arg 1; arg 2; rw [W.eq, rebuild]
  simp only [← Matrix.mul_assoc, W.right, Matrix.one_mul]
  rw [Matrix.mul_assoc, W.right, Matrix.mul_one]

theorem in_other_basis :
    W.Oᵀ * A * W.O = (changeBasis V W)ᵀ * diagonal V.d * changeBasis V W := by
  conv => lhs; arg 1; arg 2; rw [V.eq, rebuild]
  rw [change_transpose]
  simp only [changeBasis, Matrix.mul_assoc]

theorem basis_diagonal (j : I) : (W.Oᵀ * A * W.O) j j = ∑ i, lhs V W (i,j) := by
  rw [in_other_basis, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_diagonal, transpose_apply]
  simp only [lhs]
  ring

theorem support (h : ∃ c : ℝ, (c • B - A).PosSemidef)
    (z : I × I) (hp : 0 < lhs V W z) : 0 < rhs V W z := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨i,j⟩ := z
  have hh : (W.Oᵀ * (c • B - A) * W.O).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.conjTranspose_mul_mul_same W.O
  have ht := hh.diag_nonneg (i := j)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    in_basis, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq,
    basis_diagonal V W] at ht
  have hle : lhs V W (i,j) ≤ c * W.d j :=
    (single_le_sum (f := fun l => lhs V W (l,j)) (fun _ _ => lhs_nn _ _ _) (mem_univ i)).trans
      (sub_nonneg.mp ht)
  have hj : 0 < W.d j := (W.nn j).lt_of_ne fun he => by
    rw [← he, mul_zero] at hle
    exact (not_lt_of_ge hle) hp
  exact mul_pos hj (pos_of_mul_pos_right hp (V.nn i))

end LogRank.Photon
