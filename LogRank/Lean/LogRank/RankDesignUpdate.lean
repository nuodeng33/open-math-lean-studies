module

public import LogRank.BlockMomentWhite
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Ring.GeomSum

/-! A rank-one determinant comparison bounds a column's squared length in
the inverse covariance metric. The geometric sum gives the exact slope at zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RankDesign

open Finset Matrix

private theorem slope {w : ℝ} {n : ℕ}
    (h : ∀ t : ℝ, 0 < t → 1 + t*w ≤ (1+t)^n) : w ≤ n := by
  let f : ℝ → ℝ := fun t => ∑ j ∈ range n, (1+t)^j
  have hc : Continuous f :=
    continuous_finsetSum _ fun j _ => (continuous_const.add continuous_id).pow j
  have hs : Set.Ioi (0 : ℝ) ⊆ {t | w ≤ f t} := by
    intro t ht
    change 0 < t at ht
    change w ≤ ∑ j ∈ range n, (1+t)^j
    apply le_of_mul_le_mul_right _ ht
    have he := geom_sum_mul (1+t) n
    rw [add_sub_cancel_left] at he
    rw [he,mul_comm w,le_sub_iff_add_le']
    exact h t ht
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_rfl
  have hw : w ≤ f 0 := closure_minimal hs (isClosed_le continuous_const hc) hz
  simpa [f] using hw

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

theorem update (hA : IsUnit A.det) (v : I → ℝ) (t : ℝ) :
    (A + t • vecMulVec v v).det = A.det * (1 + t * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have he : A + t • vecMulVec v v = A * (1 + vecMulVec (t • (A⁻¹ *ᵥ v)) v) := by
    rw [Matrix.mul_add,Matrix.mul_one,mul_vecMulVec,mulVec_smul,mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA,one_mulVec,smul_vecMulVec]
  rw [he,det_mul,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul]

theorem leverage (hA : 0 < A.det) (v : I → ℝ)
    (h : ∀ t : ℝ, 0 < t → (A + t • vecMulVec v v).det ≤ ((1+t) • A).det) :
    v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ Fintype.card I := by
  apply slope
  intro t ht
  have hh := h t ht
  rw [update (isUnit_iff_ne_zero.mpr hA.ne'),det_smul,mul_comm _ A.det] at hh
  exact le_of_mul_le_mul_left hh hA

end LogRank.RankDesign
